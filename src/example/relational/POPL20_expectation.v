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
  relational_judgment.

Import hermitian tensor2 superop lfpred numFieldNormedType.Exports cqstate language assertion
  semantics coupling relational_judgment DefaultQMem.Exports Order.TTheory Order.LTheory
  GRing.Theory Num.Def Num.Theory Summable.Exports VDistr.Exports ExtNumTopology
  quantum.HermitianTopology complex.

(**md**************************************************************************)
(* # Relational quantum expectation logic                                     *)
(*                                                                            *)
(* ## Interfaces                                                              *)
(*                                                                            *)
(* reward_measurement_property == branch couplings satisfying the expected    *)
(*                                reward bound.                               *)
(*             independent_pre == pullbacks for independently selected        *)
(*                                outcomes.                                   *)
(*        independent_loop_pre == the corresponding two-outcome loop          *)
(*                                precondition.                               *)
(*                rqpd_derives == effect-valued command derivations with side *)
(*                                conditions.                                 *)
(*              register_kraus == concrete Kraus families for skip, unitary   *)
(*                                commands and initialization.                *)
(*         rqpd_kernel_derives == the kernel extension with separable         *)
(*                                framing.                                    *)
(*                                                                            *)
(* ## Main results                                                            *)
(*                                                                            *)
(* rqpd_calculus_soundness_statement                                          *)
(*                             == command derivations satisfy reward validity *)
(*                                with the termination-mass deficit.          *)
(* rqpd_kernel_soundness_statement                                            *)
(*                             == the framed kernel calculus satisfies its    *)
(*                                reward judgment.                            *)
(* rqpd_case_independent_statement                                            *)
(*                             == independent instrument branches give the    *)
(*                                case rule.                                  *)
(* rqpd_loop_independent_statement                                            *)
(*                             == the independent loop rule holds under its   *)
(*                                explicit side conditions.                   *)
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
Local Notation S := (Countable.clone cmem _).

Definition reward_measurement_property {O : finType} (G : side_condition)
    (M N : O -> semantics.kernel) A (B : O -> joint_observable) : Prop :=
  forall g, state_wf g -> G g -> exists out : O -> joint_state,
    (forall o, exact_coupling
      (apply_kernel (M o) (left g)) (apply_kernel (N o) (right g)) (out o)) /\
    reward_expect A g <= \sum_o reward_expect (B o) (out o).

Definition reward_measurement_left {O : finType}
    (M : O -> semantics.kernel) A (B : O -> joint_observable) : Prop :=
  forall g, state_wf g -> exists out : O -> joint_state,
    (forall o, state_wf (out o) /\
      left (out o) = apply_kernel (M o) (left g)) /\
    sum_unary (fun o => right (out o)) = right g /\
    reward_expect A g <= \sum_o reward_expect (B o) (out o).

Definition reward_measurement_right {O : finType}
    (M : O -> semantics.kernel) A (B : O -> joint_observable) : Prop :=
  forall g, state_wf g -> exists out : O -> joint_state,
    (forall o, state_wf (out o) /\
      right (out o) = apply_kernel (M o) (right g)) /\
    sum_unary (fun o => left (out o)) = left g /\
    reward_expect A g <= \sum_o reward_expect (B o) (out o).

Definition independent_pre {O T : finType} (selected : O -> T -> bool)
    (M : O -> semantics.kernel) (N : T -> semantics.kernel)
    (A : O -> T -> joint_observable) : joint_observable :=
  fun st => \sum_o \sum_t if selected o t
    then kernel_pullback_left (M o) (kernel_pullback_right (N t) (A o t)) st
    else 0.

Definition independent_loop_pre (M N : bool -> semantics.kernel)
    (A B : joint_observable) : joint_observable :=
  fun st => kernel_pullback_left (M false) (kernel_pullback_right (N false) A) st +
            kernel_pullback_left (M true) (kernel_pullback_right (N true) B) st.

Definition matrix_reward_valid_under {H K : chsType}
    (G : 'End(tensor_space H K) -> Prop) (E : 'End(H) -> 'End(H)) (F : 'End(K) -> 'End(K))
    (A B : 'End(tensor_space H K)) : Prop :=
  A \is obslf /\ B \is obslf /\ forall x, x \is denlf -> G x ->
  exists y, matrix_exact
    (E (@ptracef2 H H K (H ⊗d K) (H ⊗d K) x))
    (F (@ptracef1 H K K (H ⊗d K) (H ⊗d K) x)) y /\
    Re (\Tr (A \o x)) <= Re (\Tr (B \o y)) + Re (\Tr x) - Re (\Tr y).

Section SeparableFrame.

Context {H K V W : chsType}.
Local Notation Active := (tensor_space H K).

Definition cq_frame_reward {L : chsType}
    (A d : (store * store)%type -> 'End(L)) : R :=
  Re (sum (fun st => \Tr (A st \o d st))).

Definition cq_active_reward_valid (G : ((store * store)%type -> 'End(Active)) -> Prop)
    (E : semType store store H H) (F : semType store store K K)
    (A B : (store * store)%type -> 'End(Active)) : Prop :=
  (forall st, A st \is obslf /\ B st \is obslf) /\
  forall g, state_wf g -> G g -> exists out,
    exact_coupling
      (apply_kernel E (@marginal_left store store H K g))
      (apply_kernel F (@marginal_right store store H K g)) out /\
    cq_frame_reward A g <= cq_frame_reward B out + mass g - mass out.

End SeparableFrame.

Inductive rqpd_derives : side_condition -> joint_observable -> command -> command ->
    joint_observable -> Prop :=
| RD_skip G A : effect A -> rqpd_derives G A Skip Skip A
| RD_channel A c1 c2 : effect A -> ast c1 -> ast c2 ->
    rqpd_derives true_side (joint_wp c1 c2 A) c1 c2 A
| RD_consequence G A A' B B' c1 c2 : effect A -> effect B ->
    (forall st, A st ⊑ A' st) -> (forall st, B' st ⊑ B st) ->
    rqpd_derives G A' c1 c2 B' -> rqpd_derives G A c1 c2 B
| RD_weaken G D A B c1 c2 : side_implies D G ->
    rqpd_derives G A c1 c2 B -> rqpd_derives D A c1 c2 B
| RD_sequence G D A B T c1 c2 d1 d2 :
    rqpd_derives G A c1 c2 B -> rqpd_derives D B d1 d2 T ->
    coupling_entails G D c1 c2 ->
    rqpd_derives G A (Sequence c1 d1) (Sequence c2 d2) T
| RD_case (O : finType) G (w : O -> R) (A : O -> joint_observable) B c1 c2 :
    (forall o, 0 <= w o) -> \sum_o w o = 1 ->
    (forall o, rqpd_derives G (A o) c1 c2 B) ->
    rqpd_derives G (fun st => \sum_o (w o)%:C *: A o st) c1 c2 B
| RD_measurement_case (O : finType) G (M N : O -> semantics.kernel)
    (b1 b2 : O -> command) c1 c2 A B T :
    complete_instrument M -> complete_instrument N ->
    case_realizes c1 M b1 -> case_realizes c2 N b2 -> effect A -> effect T ->
    reward_measurement_property G M N A B ->
    (forall o, rqpd_derives true_side (B o) (b1 o) (b2 o) T) ->
    rqpd_derives G A c1 c2 T
| RD_measurement_loop M N b1 b2 l1 l2 A B T :
    complete_instrument M -> complete_instrument N ->
    loop_realizes l1 M b1 -> loop_realizes l2 N b2 -> effect A -> effect T ->
    reward_measurement_property (marginal_side (measurement_agreement M N))
      M N A (fun o => if o then B else T) -> rqpd_derives true_side B b1 b2 A ->
    rqpd_derives (marginal_side (loop_measurement_agreement M N b1 b2)) A l1 l2 T
| RD_case_independent (O T : finType)
    (selected : O -> T -> bool) (M : O -> semantics.kernel)
    (N : T -> semantics.kernel) (b1 : O -> command) (b2 : T -> command)
    c1 c2 A B :
    complete_instrument M -> complete_instrument N ->
    case_realizes c1 M b1 -> case_realizes c2 N b2 ->
    (forall o, ast (b1 o)) -> (forall t, ast (b2 t)) -> effect B ->
    (forall o t, selected o t -> rqpd_derives true_side (A o t) (b1 o) (b2 t) B) ->
    rqpd_derives true_side (independent_pre selected M N A) c1 c2 B
| RD_loop_independent M N body1 body2 loop1 loop2 A B :
    complete_instrument M -> complete_instrument N ->
    loop_realizes loop1 M body1 -> loop_realizes loop2 N body2 ->
    ast loop1 -> ast loop2 -> effect A ->
    rqpd_derives true_side B body1 body2 (independent_loop_pre M N A B) ->
    rqpd_derives true_side (independent_loop_pre M N A B) loop1 loop2 A
| RD_case_left (O : finType)
    (M : O -> semantics.kernel) (body : O -> command) c d A B T :
    complete_instrument M -> case_realizes c M body -> effect A -> effect T ->
    reward_measurement_left M A B ->
    (forall o, rqpd_derives true_side (B o) (body o) d T) -> rqpd_derives true_side A c d T
| RD_case_right (O : finType)
    (M : O -> semantics.kernel) (body : O -> command) c d A B T :
    complete_instrument M -> case_realizes d M body -> effect A -> effect T ->
    reward_measurement_right M A B ->
    (forall o, rqpd_derives true_side (B o) c (body o) T) -> rqpd_derives true_side A c d T
| RD_loop_left M body loop A B T :
    complete_instrument M -> loop_realizes loop M body -> ast loop ->
    effect A -> effect T -> reward_measurement_left M A (fun o => if o then B else T) ->
    rqpd_derives true_side B body Skip A -> rqpd_derives true_side A loop Skip T
| RD_loop_right M body loop A B T :
    complete_instrument M -> loop_realizes loop M body -> ast loop ->
    effect A -> effect T -> reward_measurement_right M A (fun o => if o then B else T) ->
    rqpd_derives true_side B Skip body A -> rqpd_derives true_side A Skip loop T.

(* Figures 3 and 4. Skip supplies the single identity Kraus operator for a
   one-sided rule. A register reset uses |phi><i| on the register and the
   identity on the remaining memory. *)
Inductive register_kraus : forall O : finType,
    (store -> O -> 'End(Hq)) -> command -> Prop :=
| RK_skip : @register_kraus [the finType of (unit : Type)] (fun _ _ => \1) Skip
| RK_unitary u (q : wf_qreg u) (U : uexpr (eval_qtype u)) :
    @register_kraus [the finType of (unit : Type)]
      (fun s _ => liftf_lf (tf2f q q (esem U s))) (Unitary q U)
| RK_initialize u (q : wf_qreg u) (phi : sexpr (eval_qtype u)) :
    @register_kraus [the finType of 'I_(dim 'H[msys]_(mset q))]
      (fun s i => liftf_lf [> tv2v q (esem phi s : ('Ht u : hermitianType)); eb i <])
      (Initialize q phi).

Definition register_reward_pullback {O T : finType}
    (K : store -> O -> 'End(Hq)) (L : store -> T -> 'End(Hq))
    (A : joint_observable) : joint_observable :=
  fun st => \sum_i \sum_j
    let k := tensor_op (K st.1 i) (L st.2 j) in k^A \o A st \o k.

(* A framed command lives on larger spaces. Program leaves carry their
   ordinary command derivations; each frame constructor fixes the enlarged
   kernels by pointwise tensoring with identity. Side conditions are tested
   on every active factor of a separable input. *)
Inductive rqpd_kernel_derives : forall H K : chsType,
    (((store * store)%type -> 'End(tensor_space H K)) -> Prop) ->
    ((store * store)%type -> 'End(tensor_space H K)) ->
    semType store store H H -> semType store store K K ->
    ((store * store)%type -> 'End(tensor_space H K)) -> Prop :=
| RKD_program G A B c d : rqpd_derives G A c d B ->
    @rqpd_kernel_derives Hq Hq G A (denote c) (denote d) B
| RKD_frame (H K V W : chsType)
    (U : 'FGI(tensor_space (tensor_space H K) (tensor_space V W),
              tensor_space (tensor_space H V) (tensor_space K W)))
    G A B E F
    (Efull : semType store store (tensor_space H V) (tensor_space H V))
    (Ffull : semType store store (tensor_space K W) (tensor_space K W))
    (Cframe : 'FO(tensor_space V W)) :
    frame_identification U -> @rqpd_kernel_derives H K G A E F B ->
    (forall s t x, Efull s t x = tensor_map (E s t) (\:1 : 'SO(V)) x) ->
    (forall s t x, Ffull s t x = tensor_map (F s t) (\:1 : 'SO(W)) x) ->
    @rqpd_kernel_derives (tensor_space H V) (tensor_space K W)
      (cq_frame_decomposition U G)
      (fun st => framed_operator U (A st) Cframe) Efull Ffull
      (fun st => framed_operator U (B st) Cframe).

(* IndependentPreconditions *)

Lemma observable_sum_reward (F : finType) (I : countType) (H : chsType)
  (A : F -> I -> 'End(H)) (g : I -> 'End(H)) :
  (forall f i, A f i \is obslf) -> state_wf g ->
  Re (sum (fun i => \Tr ((\sum_f A f i) \o g i))) =
  \sum_f Re (sum (fun i => \Tr(A f i \o g i))).
Proof.
move => ea wg;
  under eq_sum do rewrite linear_suml/= linear_sum/=.
rewrite (raw_sum_finite (fun f => bounded_trace_summable (effect_cost (ea f)).2 wg.1 wg.2.1)).
exact: raddf_sum.
Qed.

Section IndependentPreconditions.

Let H := Hq.
Let HK := Hjoint.
Variable (O T : finType) (selected : O -> T -> bool)
  (M : O -> kernel) (N : T -> kernel)
  (A : O -> T -> @joint_observable).
Hypothesis ae : forall o t, selected o t -> effect (A o t).
Definition term (ot : O * T) st := if selected ot.1 ot.2 then
  kernel_pullback_left (M ot.1) (kernel_pullback_right (N ot.2) (A ot.1 ot.2)) st else 0.
Lemma term_effect ot : effect (term ot).
Proof.
move => st;
  rewrite /term;
  case sval : (selected ot.1 ot.2);
  last exact: is_obslf.
exact (@pair_effect (M ot.1) (N ot.2) (A ot.1 ot.2) (@ae ot.1 ot.2 sval) st).
Qed.

Lemma preE st : independent_pre selected M N A st = \sum_ot term ot st.
Proof.
by rewrite /independent_pre pair_bigV.
Qed.

Lemma pre_pairing g (wg : state_wf g) :
  reward_expect (independent_pre selected M N A) g =
  \sum_o \sum_t if selected o t then reward_expect (A o t) (mid (M o) (N t) wg) else 0.
Proof.
rewrite /reward_expect;
  under eq_sum do rewrite preE.
rewrite (observable_sum_reward term_effect wg) pair_bigV/=.
apply: eq_bigr => o _;
  apply: eq_bigr => t _;
  case sval : (selected o t).
- change (reward_expect (term (o, t)) g = reward_expect (A o t) (mid (M o) (N t) wg)).
  have et : term (o, t) = kernel_pullback_left (M o) (kernel_pullback_right (N t) (A o t)).
    by apply/funext => st;
    rewrite /term sval.
  rewrite et;
    exact: (@pair_pairing (M o) (N t) (A o t) g (@ae o t sval) wg).
- rewrite /term/= sval;
    under eq_sum do rewrite comp_lfun0l linear0.
  by rewrite summable_sum_cst0.
Qed.

Lemma pre_positive st : 0 ⊑ independent_pre selected M N A st.
Proof.
rewrite preE;
  apply: sumv_ge0 => ot _;
  exact: obsf_ge0 (ObsLf_Build (term_effect ot st)).
Qed.

Lemma pre_reward_mass (cm : complete_instrument M) (cn : complete_instrument N)
  g (wg : state_wf g) :
  reward_expect (independent_pre selected M N A) g <= raw_mass g.
Proof.
rewrite pre_pairing - (mids_mass cm cn wg).
apply: ler_sum => o _;
  apply: ler_sum => t _;
  case sval : (selected o t).
- have ub st : A o t st ⊑ (1 : R)%:C *: (\1 : 'End(HK)).
    by rewrite rmorph1 scale1r;
    exact: obslf_le1 (@ae o t sval st).
  have h := @reward_mass_bound [the countType of (S * S)%type] HK (A o t) (mid (M o) (N t) wg) 1
  (effect_cost (@ae o t sval)).2 ub (mid_wf (M o) (N t) wg).1 (mid_wf (M o) (N t) wg).2.1.
  by move: h;
    rewrite mul1r.
- exact: raw_mass_ge0 (mid_wf (M o) (N t) wg).
Qed.

Lemma pre_effect (cm : complete_instrument M) (cn : complete_instrument N) :
  effect (independent_pre selected M N A).
Proof.
move => st;
  rewrite obslfE;
  apply/andP;
  split;
  first exact: pre_positive.
apply/lef_trden => rho;
  rewrite comp_lfun1l.
pose g := cqstate.point st rho.
have wg : state_wf g := vdistr_state_wf g.
have pp : reward_expect (independent_pre selected M N A) g =
  Re (\Tr (independent_pre selected M N A st \o rho)).
  rewrite /reward_expect.
  rewrite (fin_supp_sum (S := [fset st]%fset)).
- move => u;
    rewrite in_fset1 => nu;
    by rewrite /g pointE (negbTE nu) comp_lfun0r linear0.
- by rewrite psum1 /g pointE eqxx.
  have bnd := pre_reward_mass cm cn wg.
  have rm := congr1 (fun z : C => Re z) (@raw_native_mass _ _ g).
  rewrite /g cqstate.point_mass/= in rm.
  rewrite pp rm in bnd.
  have pr : independent_pre selected M N A st \is psdlf by rewrite psdlfE;
    exact: pre_positive.
  have p1 := psdlf_TrM pr (denlf_psd (is_denlf rho)).
  have p2 := psdlf_trlf (denlf_psd (is_denlf rho)).
  rewrite - (RRe_real (ger0_real p1)) - (RRe_real (ger0_real p2)) lecR.
  exact: bnd.
Qed.

End IndependentPreconditions.

(* UnitKernelFrameMatrix *)

Section UnitKernelFrameMatrix.

Context {H K : chsType}.
Lemma left_unit (g : unit * unit -> 'End(tensor_space H K)) :
  marginal_left g = fun _ : unit => @ptracef2 H H K _ _ (g (tt, tt)).
Proof.
apply/funext => t;
  case: t;
  by rewrite /marginal_left sum_unit.
Qed.

Lemma right_unit (g : unit * unit -> 'End(tensor_space H K)) :
  marginal_right g = fun _ : unit => @ptracef1 H K K _ _ (g (tt, tt)).
Proof.
apply/funext => t;
  case: t;
  by rewrite /marginal_right sum_unit.
Qed.

Lemma exact_unit_matrix rho sigma (g : unit * unit -> 'End(tensor_space H K)) :
  exact_coupling (fun _ : unit => rho)(fun _ : unit => sigma)g ->
  matrix_exact rho sigma (g (tt, tt)).
Proof.
move => eg;
  split.
- apply/denlfP;
    split;
    first exact: eg.2.2.1.1(tt, tt).
  rewrite - (RRe_real (hermlf_trlf (psdlf_herm (eg.2.2.1.1(tt, tt))))).
  change (is_true ((Re (\Tr(g (tt, tt))))%:C <= (1 : R)%:C));
    rewrite lecR.
  have h := eg.2.2.1.2.2;
    by move: h;
    rewrite /mass /raw_mass sum_unit_pair.
- split.
  + have h := congr1 (fun f => f tt)eg.2.2.2.1;
      by move: h;
      rewrite /marginal_left sum_unit.
  + have h := congr1 (fun f => f tt)eg.2.2.2.2;
      by move: h;
      rewrite /marginal_right sum_unit.
Qed.

Lemma matrix_unit_exact (E : 'QO(H)) (F : 'QO(K))
  (x y : 'End(tensor_space H K)) : x \is denlf ->
  matrix_exact (E (@ptracef2 H H K _ _ x))(F (@ptracef1 H K K _ _ x))y ->
  kernel_exact (unit_kernel E)(unit_kernel F)(fun _ : unit * unit => x)(fun _ : unit * unit => y).
Proof.
move => dx ey.
have wx := pair_constant_wf dx.
have [wl wr] := marginals_wf_statement wx.
have we := @kernel_run_wf _ H (unit_kernel E) _ wl.
have wf := @kernel_run_wf _ K (unit_kernel F) _ wr.
rewrite left_unit unit_kernel_run in we.
rewrite right_unit unit_kernel_run in wf.
rewrite /kernel_exact left_unit right_unit !unit_kernel_run.
split;
  first exact: we.
split;
  first exact: wf.
split;
  first exact: pair_constant_wf ey.1.
split;
  apply/funext => t;
  case: t;
  rewrite ?left_unit ?right_unit;
  exact: ey.2.1 || exact: ey.2.2.
Qed.

Lemma unit_reward (A : 'End(tensor_space H K)) (g : unit * unit -> 'End(tensor_space H K)) :
  reward (fun _ : unit * unit => A)g = Re (\Tr(A \o g (tt, tt))).
Proof.
by rewrite /reward sum_unit_pair.
Qed.

Lemma primary_unit_matrix_reward (G : 'End(tensor_space H K) -> Prop)
  (A B : 'End(tensor_space H K)) (E : 'QO(H)) (F : 'QO(K)) :
  A \is obslf -> B \is obslf -> kernel_ast (unit_kernel E) -> kernel_ast (unit_kernel F) ->
  kernel_normalization_closed (unit_side G) ->
  kernel_partial_under (unit_side G)(kernel_complement (fun _ : unit * unit => A))
  (unit_kernel E)(unit_kernel F)(kernel_complement (fun _ : unit * unit => B)) ->
  matrix_reward_valid_under G E F A B.
Proof.
move => ea eb ae af closed v;
  split => //;
  split => // x dx gx.
have wx := pair_constant_wf dx.
have [out[ew rew]] := kernel_partial_reward (fun _ => ea)(fun _ => eb) ae af closed v wx gx.
exists(out (tt, tt));
  split.
- rewrite /kernel_exact left_unit right_unit !unit_kernel_run in ew.
  exact: exact_unit_matrix ew.
- by move: rew;
    rewrite !unit_reward /mass /raw_mass !sum_unit_pair.
Qed.

Lemma matrix_reward_unit_primary (G : 'End(tensor_space H K) -> Prop)
  (A B : 'End(tensor_space H K)) (E : 'QO(H)) (F : 'QO(K)) :
  matrix_reward_valid_under G E F A B ->
  kernel_partial_under (unit_side G)(kernel_complement (fun _ : unit * unit => A))
  (unit_kernel E)(unit_kernel F)(kernel_complement (fun _ : unit * unit => B)).
Proof.
move => [ea[eb v]];
  apply: kernel_reward_partial (fun _ => ea)(fun _ => eb) _.
move => g wg gg.
have dx : g (tt, tt) \is denlf.
  apply/denlfP;
  split;
  first exact: wg.1.
  have h := wg.2.2;
  rewrite /mass /raw_mass sum_unit_pair in h.
  by rewrite - (RRe_real (ger0_real (psdlf_trlf (wg.1(tt, tt))))) lecR.
have [out[ey rew]] := v (g (tt, tt)) dx gg.
exists(fun _ : unit * unit => out);
  split.
- have ex := matrix_unit_exact dx ey.
  have eg : g = (fun _ : unit * unit => g (tt, tt)).
    by apply/funext => t;
    case: t => a b;
    case: a;
    case: b.
  by rewrite eg.
- by rewrite !unit_reward /mass /raw_mass !sum_unit_pair.
Qed.

End UnitKernelFrameMatrix.

(* RewardCoupledLoopStep *)

Section RewardCoupledLoopStep.

Lemma rewardCoupledLoopStep_native_run_mass_le c (d : @unary_state) :
  state_wf d -> raw_mass (run c d) <= raw_mass d.
Proof.
move => wd;
  have h := @apply_mass store store Hq
  (@denote c) (state_of_wf wd).
rewrite - (lecR (raw_mass (run c d)) (raw_mass d)).
change ((raw_mass (run c d))%:C <= (raw_mass d)%:C).
have wl := @run_preserves_state_statement c d wd.
rewrite (raw_mass_norm wl.1 wl.2.1) (raw_mass_norm wd.1 wd.2.1).
by move: h;
  rewrite !mass_norm.
Qed.

Variables (M N : bool -> kernel)
  (b1 b2 : command) (A B T : @joint_observable).
Hypotheses (cm : complete_instrument M) (cn : complete_instrument N)
  (ea : effect A) (et : effect T)
  (meas : reward_measurement_property (marginal_side (measurement_agreement M N))
  M N A (fun o => if o then B else T))
  (body : valid_rqpd B b1 b2 A).
Definition rewardCoupledLoopStep_good (g : @joint_state) := state_wf g /\ loop_measurement_agreement M N b1 b2 (left g) (right g).
Lemma instrument_mass_bool (K : bool -> kernel) d :
  complete_instrument K -> state_wf d ->
  raw_mass (apply_kernel (K true) d) + raw_mass (apply_kernel (K false) d) = raw_mass d.
Proof.
move => ck wd;
  have h := @ck d wd.
change (raw_mass (sum_unary (fun o => apply_kernel (K o) d)) = raw_mass d) in h.
by move: h;
  rewrite /sum_unary (raw_mass_finite (fun o => (@apply_kernel_wf (K o) d wd).2.1)) big_bool.
Qed.

Lemma agreement0 g : rewardCoupledLoopStep_good g -> measurement_agreement M N (left g) (right g).
Proof.
move => gg;
  have ff := gg.2 0%N;
  change (raw_mass (apply_kernel (M false) (left g)) = raw_mass (apply_kernel (N false) (right g))) in ff.
have [wl wr] := marginals_wf_statement gg.1.
have ml := instrument_mass_bool cm wl;
  have mr := instrument_mass_bool cn wr.
have [gl gr] := marginals_mass_statement gg.1.
move => [|];
  last exact: ff.
apply: (@addrI _ (raw_mass (apply_kernel (M false) (left g)))).
rewrite (addrC (raw_mass (apply_kernel (M false) (left g))))
  (addrC (raw_mass (apply_kernel (M false) (left g))) (raw_mass (apply_kernel (N true) (right g)))).
by rewrite ml ff mr gl gr.
Qed.

Lemma live_shift (K : kernel) (c : command) n (d : @unary_state) :
  live_state K c n (run c (apply_kernel K d)) = live_state K c n.+1 d.
Proof.
by elim: n => [//|n IH];
  rewrite /= IH.
Qed.

Definition rewardCoupledLoopStep_measurementP g (h : bool -> @joint_state) : Prop :=
  (forall o, exact_coupling (apply_kernel (M o) (left g))
  (apply_kernel (N o) (right g)) (h o)) /\
  reward_expect A g <= \sum_o reward_expect (if o then B else T) (h o).
Definition rewardCoupledLoopStep_measured g := xget (fun _ _ => (0 : 'End(Hjoint))) [set h | rewardCoupledLoopStep_measurementP g h].
Lemma rewardCoupledLoopStep_measuredP g : rewardCoupledLoopStep_good g -> rewardCoupledLoopStep_measurementP g (rewardCoupledLoopStep_measured g).
Proof.
move => gg;
  rewrite /rewardCoupledLoopStep_measured;
  apply: xgetPex;
  exact: meas g gg.1 (agreement0 gg).
Qed.

Definition rewardCoupledLoopStep_nextP g (h : @joint_state) : Prop :=
  exact_witness b1 b2 (rewardCoupledLoopStep_measured g true) h /\
  reward_expect B (rewardCoupledLoopStep_measured g true) <= reward_expect A h + raw_mass (rewardCoupledLoopStep_measured g true) - raw_mass h.
Definition rewardCoupledLoopStep_next g := xget (fun _ => (0 : 'End(Hjoint))) [set h | rewardCoupledLoopStep_nextP g h].
Lemma rewardCoupledLoopStep_nextP_holds g : rewardCoupledLoopStep_good g -> rewardCoupledLoopStep_nextP g (rewardCoupledLoopStep_next g).
Proof.
move => gg;
  rewrite /rewardCoupledLoopStep_next;
  apply: xgetPex.
exact: body.2.2 _ ((rewardCoupledLoopStep_measuredP gg).1 true).2.2.1.
Qed.

Definition rewardCoupledLoopStep_terminated g := rewardCoupledLoopStep_measured g false.
Lemma rewardCoupledLoopStep_terminated_wf g : rewardCoupledLoopStep_good g -> state_wf (rewardCoupledLoopStep_terminated g).
Proof.
move => gg;
  exact: ((rewardCoupledLoopStep_measuredP gg).1 false).2.2.1.
Qed.

Lemma rewardCoupledLoopStep_measured_mass g : rewardCoupledLoopStep_good g ->
  raw_mass (rewardCoupledLoopStep_measured g true) + raw_mass (rewardCoupledLoopStep_measured g false) = raw_mass g.
Proof.
move => gg;
  have wl := (marginals_wf_statement gg.1).1.
have hs o := (@apply_kernel_wf (M o) _ wl).2.1.
have h := @cm _ wl.
change (raw_mass (sum_unary (fun o => apply_kernel (M o) (left g))) = raw_mass (left g)) in h.
rewrite /sum_unary (raw_mass_finite hs) big_bool in h.
have em o : raw_mass (apply_kernel (M o) (left g)) = raw_mass (rewardCoupledLoopStep_measured g o).
  have hm := (@marginals_mass_statement store store Hq Hq _ ((rewardCoupledLoopStep_measuredP gg).1 o).2.2.1).1.
  by rewrite ((rewardCoupledLoopStep_measuredP gg).1 o).2.2.2.1 in hm.
by rewrite (em true) (em false) (@marginals_mass_statement store store Hq Hq g gg.1).1 in h.
Qed.

Lemma rewardCoupledLoopStep_next_mass_le g : rewardCoupledLoopStep_good g -> raw_mass (rewardCoupledLoopStep_next g) <= raw_mass (rewardCoupledLoopStep_measured g true).
Proof.
move => gg;
  have hn := rewardCoupledLoopStep_nextP_holds gg.
have em := (@marginals_mass_statement store store Hq Hq (rewardCoupledLoopStep_next g) hn.1.2.2.1).1.
rewrite - em hn.1.2.2.2.1.
have le := @rewardCoupledLoopStep_native_run_mass_le b1 _ (marginals_wf_statement ((rewardCoupledLoopStep_measuredP gg).1 true).2.2.1).1.
have mt := (@marginals_mass_statement store store Hq Hq _ ((rewardCoupledLoopStep_measuredP gg).1 true).2.2.1).1.
by rewrite mt in le.
Qed.

Lemma rewardCoupledLoopStep_exit_next_mass g : rewardCoupledLoopStep_good g -> raw_mass (rewardCoupledLoopStep_terminated g) + raw_mass (rewardCoupledLoopStep_next g) <= raw_mass g.
Proof.
move => gg;
  apply: (le_trans (lerD (lexx _) (rewardCoupledLoopStep_next_mass_le gg))).
by rewrite /rewardCoupledLoopStep_terminated addrC (rewardCoupledLoopStep_measured_mass gg).
Qed.

Lemma rewardCoupledLoopStep_next_marginals g : rewardCoupledLoopStep_good g ->
  left (rewardCoupledLoopStep_next g) = run b1 (apply_kernel (M true) (left g)) /\
  right (rewardCoupledLoopStep_next g) = run b2 (apply_kernel (N true) (right g)).
Proof.
move => gg;
  have hn := rewardCoupledLoopStep_nextP_holds gg;
  have hm := (rewardCoupledLoopStep_measuredP gg).1 true.
split;
  [rewrite /left hn.1.2.2.2.1 /left hm.2.2.2.1|rewrite /right hn.1.2.2.2.2 /right hm.2.2.2.2];
  reflexivity.
Qed.

Lemma rewardCoupledLoopStep_next_good g : rewardCoupledLoopStep_good g -> rewardCoupledLoopStep_good (rewardCoupledLoopStep_next g).
Proof.
move => gg;
  split;
  first exact: (rewardCoupledLoopStep_nextP_holds gg).1.2.2.1.
move => n;
  have [il ir] := rewardCoupledLoopStep_next_marginals gg.
rewrite il ir !live_shift;
  exact: gg.2 n.+1.
Qed.

Lemma rewardCoupledLoopStep_iter_good n g : rewardCoupledLoopStep_good g -> rewardCoupledLoopStep_good (iter n rewardCoupledLoopStep_next g).
Proof.
elim: n => [//|n IH gg];
  exact: rewardCoupledLoopStep_next_good (IH gg).
Qed.

Lemma rewardCoupledLoopStep_iter_marginals n g : rewardCoupledLoopStep_good g ->
  left (iter n rewardCoupledLoopStep_next g) = live_state (M true) b1 n (left g) /\
  right (iter n rewardCoupledLoopStep_next g) = live_state (N true) b2 n (right g).
Proof.
move => gg;
  elim: n => [//|n [il ir]].
by rewrite iterS (rewardCoupledLoopStep_next_marginals (rewardCoupledLoopStep_iter_good n gg)).1 (rewardCoupledLoopStep_next_marginals (rewardCoupledLoopStep_iter_good n gg)).2 /= il ir.
Qed.

Lemma rewardCoupledLoopStep_terminated_iter_marginals n g : rewardCoupledLoopStep_good g ->
  left (rewardCoupledLoopStep_terminated (iter n rewardCoupledLoopStep_next g)) = apply_kernel (M false) (live_state (M true) b1 n (left g)) /\
  right (rewardCoupledLoopStep_terminated (iter n rewardCoupledLoopStep_next g)) = apply_kernel (N false) (live_state (N true) b2 n (right g)).
Proof.
move => gg;
  have hm := (rewardCoupledLoopStep_measuredP (rewardCoupledLoopStep_iter_good n gg)).1 false.
have [il ir] := rewardCoupledLoopStep_iter_marginals n gg.
split.
- by rewrite /rewardCoupledLoopStep_terminated /left hm.2.2.2.1;
    rewrite - il.
- by rewrite /rewardCoupledLoopStep_terminated /right hm.2.2.2.2;
    rewrite - ir.
Qed.

Lemma rewardCoupledLoopStep_complement_step g : rewardCoupledLoopStep_good g ->
  (expect (embed (complement T)) (rewardCoupledLoopStep_terminated g) +
  expect (embed (complement A)) (rewardCoupledLoopStep_next g) <=
  expect (embed (complement A)) g)%E.
Proof.
move => gg;
  have wt := rewardCoupledLoopStep_terminated_wf gg;
  have wn := (rewardCoupledLoopStep_next_good gg).1.
have ca := (effect_cost (complement_effect ea)).2.
have ct := (effect_cost (complement_effect et)).2.
rewrite /expect.
rewrite (bounded_expect_statement ct wt) (bounded_expect_statement ca wn) (bounded_expect_statement ca gg.1) - EFinD lee_fin.
rewrite (complement_reward et wt) (complement_reward ea wn) (complement_reward ea gg.1).
have mc := (rewardCoupledLoopStep_measuredP gg).2;
  rewrite big_bool/= in mc.
have bc := (rewardCoupledLoopStep_nextP_holds gg).2.
have wmid := ((rewardCoupledLoopStep_measuredP gg).1 true).2.2.1.
have em : raw_mass (rewardCoupledLoopStep_terminated g) + raw_mass (rewardCoupledLoopStep_measured g true) = raw_mass g.
  by rewrite /rewardCoupledLoopStep_terminated addrC (rewardCoupledLoopStep_measured_mass gg).
have cb := (proj1 (complement_cost_order _ _ _ _)) bc.
have hsum := lerD (lexx (raw_mass (rewardCoupledLoopStep_terminated g) - reward_expect T (rewardCoupledLoopStep_terminated g))) cb.
apply: (le_trans hsum).
rewrite - em.
have hmc := lerD mc (lexx (raw_mass (rewardCoupledLoopStep_terminated g) + raw_mass (rewardCoupledLoopStep_measured g true) - reward_expect T (rewardCoupledLoopStep_terminated g) - reward_expect B (rewardCoupledLoopStep_measured g true) - reward_expect A g)).
have el : reward_expect A g + (raw_mass (rewardCoupledLoopStep_terminated g) + raw_mass (rewardCoupledLoopStep_measured g true) - reward_expect T (rewardCoupledLoopStep_terminated g) - reward_expect B (rewardCoupledLoopStep_measured g true) - reward_expect A g) =
  (raw_mass (rewardCoupledLoopStep_terminated g) - reward_expect T (rewardCoupledLoopStep_terminated g)) + (raw_mass (rewardCoupledLoopStep_measured g true) - reward_expect B (rewardCoupledLoopStep_measured g true)) by ring.
have er : reward_expect B (rewardCoupledLoopStep_measured g true) + reward_expect T (rewardCoupledLoopStep_terminated g) + (raw_mass (rewardCoupledLoopStep_terminated g) + raw_mass (rewardCoupledLoopStep_measured g true) - reward_expect T (rewardCoupledLoopStep_terminated g) - reward_expect B (rewardCoupledLoopStep_measured g true) - reward_expect A g) =
  raw_mass (rewardCoupledLoopStep_terminated g) + raw_mass (rewardCoupledLoopStep_measured g true) - reward_expect A g by ring.
by move: hmc;
  rewrite el er.
Qed.

End RewardCoupledLoopStep.

(* RewardLeftLoopStep *)

Section RewardLeftLoopStep.

Variables (M : bool -> kernel)
  (b : command) (A B T : @joint_observable).
Hypotheses (cm : complete_instrument M)
  (ea : effect A) (et : effect T)
  (meas : reward_measurement_left M A (fun o => if o then B else T))
  (body : valid_rqpd B b Skip A).
Definition rewardLeftLoopStep_good (g : @joint_state) := state_wf g.
Definition rewardLeftLoopStep_measurementP g (h : bool -> @joint_state) : Prop :=
  (forall o, state_wf (h o) /\ left (h o) = apply_kernel (M o) (left g)) /\
  sum_unary (fun o => right (h o)) = right g /\
  reward_expect A g <= \sum_o reward_expect (if o then B else T) (h o).
Definition rewardLeftLoopStep_measured g := xget (fun _ _ => (0 : 'End(Hjoint))) [set h | rewardLeftLoopStep_measurementP g h].
Lemma rewardLeftLoopStep_measuredP g : rewardLeftLoopStep_good g -> rewardLeftLoopStep_measurementP g (rewardLeftLoopStep_measured g).
Proof.
move => gg;
  rewrite /rewardLeftLoopStep_measured;
  apply: xgetPex;
  exact: meas g gg.
Qed.

Definition rewardLeftLoopStep_nextP g (h : @joint_state) : Prop :=
  exact_witness b Skip (rewardLeftLoopStep_measured g true) h /\
  reward_expect B (rewardLeftLoopStep_measured g true) <= reward_expect A h + raw_mass (rewardLeftLoopStep_measured g true) - raw_mass h.
Definition rewardLeftLoopStep_next g := xget (fun _ => (0 : 'End(Hjoint))) [set h | rewardLeftLoopStep_nextP g h].
Lemma rewardLeftLoopStep_nextP_holds g : rewardLeftLoopStep_good g -> rewardLeftLoopStep_nextP g (rewardLeftLoopStep_next g).
Proof.
move => gg;
  rewrite /rewardLeftLoopStep_next;
  apply: xgetPex.
exact: body.2.2 _ ((rewardLeftLoopStep_measuredP gg).1 true).1.
Qed.

Lemma rewardLeftLoopStep_next_good g : rewardLeftLoopStep_good g -> rewardLeftLoopStep_good (rewardLeftLoopStep_next g).
Proof.
move => gg;
  exact: (rewardLeftLoopStep_nextP_holds gg).1.2.2.1.
Qed.

Definition rewardLeftLoopStep_terminated g := rewardLeftLoopStep_measured g false.
Lemma rewardLeftLoopStep_terminated_wf g : rewardLeftLoopStep_good g -> state_wf (rewardLeftLoopStep_terminated g).
Proof.
move => gg;
  exact: ((rewardLeftLoopStep_measuredP gg).1 false).1.
Qed.

Lemma rewardLeftLoopStep_next_idle g : rewardLeftLoopStep_good g -> right (rewardLeftLoopStep_next g) = right (rewardLeftLoopStep_measured g true).
Proof.
move => gg;
  have hn := (rewardLeftLoopStep_nextP_holds gg).1.2.2.2.2.
change (right (rewardLeftLoopStep_next g) = run Skip (right (rewardLeftLoopStep_measured g true))) in hn.
by rewrite (@run_skip _ (marginals_wf_statement ((rewardLeftLoopStep_measuredP gg).1 true).1).2) in hn.
Qed.

Lemma rewardLeftLoopStep_idle_partition g : rewardLeftLoopStep_good g ->
  (fun s => right (rewardLeftLoopStep_terminated g) s + right (rewardLeftLoopStep_next g) s) = right g.
Proof.
move => gg;
  rewrite (rewardLeftLoopStep_next_idle gg).
have h := (rewardLeftLoopStep_measuredP gg).2.1;
  rewrite /sum_unary in h.
have e : (fun s => right (rewardLeftLoopStep_terminated g) s + right (rewardLeftLoopStep_measured g true) s) =
  (fun s => \sum_o right (rewardLeftLoopStep_measured g o) s).
  by apply/funext => s;
  rewrite big_bool addrC.
by rewrite e.
Qed.

Lemma rewardLeftLoopStep_exit_next_mass g : rewardLeftLoopStep_good g -> raw_mass (rewardLeftLoopStep_terminated g) + raw_mass (rewardLeftLoopStep_next g) <= raw_mass g.
Proof.
move => gg.
have wt := rewardLeftLoopStep_terminated_wf gg;
  have wn := (rewardLeftLoopStep_nextP_holds gg).1.2.2.1.
have mt := (@marginals_mass_statement store store Hq Hq _ wt).2.
have mn := (@marginals_mass_statement store store Hq Hq _ wn).2.
have mg := (@marginals_mass_statement store store Hq Hq g gg).2.
rewrite - mt - mn - mg.
have rt := (marginals_wf_statement wt).2;
  have rn := (marginals_wf_statement wn).2.
have ma := @raw_mass_add store Hq _ _ rt.2.1 rn.2.1.
rewrite (rewardLeftLoopStep_idle_partition gg) in ma;
  by rewrite - ma.
Qed.

Lemma rewardLeftLoopStep_iter_good n g : rewardLeftLoopStep_good g -> rewardLeftLoopStep_good (iter n rewardLeftLoopStep_next g).
Proof.
elim: n => [//|n IH gg];
  exact: rewardLeftLoopStep_next_good (IH gg).
Qed.

Lemma rewardLeftLoopStep_next_marginal g : rewardLeftLoopStep_good g ->
  left (rewardLeftLoopStep_next g) = run b (apply_kernel (M true) (left g)).
Proof.
move => gg.
have hn := (rewardLeftLoopStep_nextP_holds gg).1.2.2.2.1.
have hm := ((rewardLeftLoopStep_measuredP gg).1 true).2.
exact (eq_trans hn (congr1 (run b) hm)).
Qed.

Lemma rewardLeftLoopStep_iter_marginal n g : rewardLeftLoopStep_good g -> left (iter n rewardLeftLoopStep_next g) = live_state (M true) b n (left g).
Proof.
move => gg;
  elim: n => [//|n IH].
by rewrite iterS (rewardLeftLoopStep_next_marginal (rewardLeftLoopStep_iter_good n gg)) /= IH.
Qed.

Lemma rewardLeftLoopStep_terminated_iter_marginal n g : rewardLeftLoopStep_good g ->
  left (rewardLeftLoopStep_terminated (iter n rewardLeftLoopStep_next g)) = apply_kernel (M false) (live_state (M true) b n (left g)).
Proof.
move => gg;
  have hm := ((rewardLeftLoopStep_measuredP (rewardLeftLoopStep_iter_good n gg)).1 false).2.
rewrite /rewardLeftLoopStep_terminated hm (rewardLeftLoopStep_iter_marginal n gg);
  reflexivity.
Qed.

Lemma rewardLeftLoopStep_complement_step g : rewardLeftLoopStep_good g ->
  (expect (embed (complement T)) (rewardLeftLoopStep_terminated g) +
  expect (embed (complement A)) (rewardLeftLoopStep_next g) <=
  expect (embed (complement A)) g)%E.
Proof.
move => gg;
  have wt := rewardLeftLoopStep_terminated_wf gg;
  have wn := rewardLeftLoopStep_next_good gg.
have ca := (effect_cost (complement_effect ea)).2.
have ct := (effect_cost (complement_effect et)).2.
rewrite /expect.
rewrite (bounded_expect_statement ct wt) (bounded_expect_statement ca wn) (bounded_expect_statement ca gg) - EFinD lee_fin.
rewrite (complement_reward et wt) (complement_reward ea wn) (complement_reward ea gg).
have mc := (rewardLeftLoopStep_measuredP gg).2.2;
  rewrite big_bool/= in mc.
have bc := (rewardLeftLoopStep_nextP_holds gg).2.
have wmid := ((rewardLeftLoopStep_measuredP gg).1 true).1.
have mt := (@marginals_mass_statement store store Hq Hq _ wt).2.
have mm := (@marginals_mass_statement store store Hq Hq _ wmid).2.
have mg := (@marginals_mass_statement store store Hq Hq g gg).2.
have sp := (rewardLeftLoopStep_measuredP gg).2.1.
have em : raw_mass (rewardLeftLoopStep_terminated g) + raw_mass (rewardLeftLoopStep_measured g true) = raw_mass g.
  have h := @raw_mass_add store Hq
    (right (rewardLeftLoopStep_terminated g)) (right (rewardLeftLoopStep_measured g true))
    (marginals_wf_statement wt).2.2.1 (marginals_wf_statement wmid).2.2.1.
  have ep : (fun s => right (rewardLeftLoopStep_terminated g) s + right (rewardLeftLoopStep_measured g true) s) = right g.
    apply/funext => s;
    have hp := congr1 (fun f : store -> 'End(Hq) => f s) sp.
    by move: hp;
    rewrite /sum_unary big_bool /= addrC.
  rewrite ep mt mm mg in h;
  exact: esym h.
have cb := (proj1 (complement_cost_order _ _ _ _)) bc.
have hsum := lerD (lexx (raw_mass (rewardLeftLoopStep_terminated g) - reward_expect T (rewardLeftLoopStep_terminated g))) cb.
apply: (le_trans hsum).
rewrite - em.
have hmc := lerD mc (lexx (raw_mass (rewardLeftLoopStep_terminated g) + raw_mass (rewardLeftLoopStep_measured g true) - reward_expect T (rewardLeftLoopStep_terminated g) - reward_expect B (rewardLeftLoopStep_measured g true) - reward_expect A g)).
have el : reward_expect A g + (raw_mass (rewardLeftLoopStep_terminated g) + raw_mass (rewardLeftLoopStep_measured g true) - reward_expect T (rewardLeftLoopStep_terminated g) - reward_expect B (rewardLeftLoopStep_measured g true) - reward_expect A g) =
  (raw_mass (rewardLeftLoopStep_terminated g) - reward_expect T (rewardLeftLoopStep_terminated g)) + (raw_mass (rewardLeftLoopStep_measured g true) - reward_expect B (rewardLeftLoopStep_measured g true)) by ring.
have er : reward_expect B (rewardLeftLoopStep_measured g true) + reward_expect T (rewardLeftLoopStep_terminated g) + (raw_mass (rewardLeftLoopStep_terminated g) + raw_mass (rewardLeftLoopStep_measured g true) - reward_expect T (rewardLeftLoopStep_terminated g) - reward_expect B (rewardLeftLoopStep_measured g true) - reward_expect A g) =
  raw_mass (rewardLeftLoopStep_terminated g) + raw_mass (rewardLeftLoopStep_measured g true) - reward_expect A g by ring.
by move: hmc;
  rewrite el er.
Qed.

End RewardLeftLoopStep.

(* RewardRightLoopStep *)

Section RewardRightLoopStep.

Variables (M : bool -> kernel)
  (b : command) (A B T : @joint_observable).
Hypotheses (cm : complete_instrument M)
  (ea : effect A) (et : effect T)
  (meas : reward_measurement_right M A (fun o => if o then B else T))
  (body : valid_rqpd B Skip b A).
Definition rewardRightLoopStep_good (g : @joint_state) := state_wf g.
Definition rewardRightLoopStep_measurementP g (h : bool -> @joint_state) : Prop :=
  (forall o, state_wf (h o) /\ right (h o) = apply_kernel (M o) (right g)) /\
  sum_unary (fun o => left (h o)) = left g /\
  reward_expect A g <= \sum_o reward_expect (if o then B else T) (h o).
Definition rewardRightLoopStep_measured g := xget (fun _ _ => (0 : 'End(Hjoint))) [set h | rewardRightLoopStep_measurementP g h].
Lemma rewardRightLoopStep_measuredP g : rewardRightLoopStep_good g -> rewardRightLoopStep_measurementP g (rewardRightLoopStep_measured g).
Proof.
move => gg;
  rewrite /rewardRightLoopStep_measured;
  apply: xgetPex;
  exact: meas g gg.
Qed.

Definition rewardRightLoopStep_nextP g (h : @joint_state) : Prop :=
  exact_witness Skip b (rewardRightLoopStep_measured g true) h /\
  reward_expect B (rewardRightLoopStep_measured g true) <= reward_expect A h + raw_mass (rewardRightLoopStep_measured g true) - raw_mass h.
Definition rewardRightLoopStep_next g := xget (fun _ => (0 : 'End(Hjoint))) [set h | rewardRightLoopStep_nextP g h].
Lemma rewardRightLoopStep_nextP_holds g : rewardRightLoopStep_good g -> rewardRightLoopStep_nextP g (rewardRightLoopStep_next g).
Proof.
move => gg;
  rewrite /rewardRightLoopStep_next;
  apply: xgetPex.
exact: body.2.2 _ ((rewardRightLoopStep_measuredP gg).1 true).1.
Qed.

Lemma rewardRightLoopStep_next_good g : rewardRightLoopStep_good g -> rewardRightLoopStep_good (rewardRightLoopStep_next g).
Proof.
move => gg;
  exact: (rewardRightLoopStep_nextP_holds gg).1.2.2.1.
Qed.

Definition rewardRightLoopStep_terminated g := rewardRightLoopStep_measured g false.
Lemma rewardRightLoopStep_terminated_wf g : rewardRightLoopStep_good g -> state_wf (rewardRightLoopStep_terminated g).
Proof.
move => gg;
  exact: ((rewardRightLoopStep_measuredP gg).1 false).1.
Qed.

Lemma rewardRightLoopStep_next_idle g : rewardRightLoopStep_good g -> left (rewardRightLoopStep_next g) = left (rewardRightLoopStep_measured g true).
Proof.
move => gg;
  have hn := (rewardRightLoopStep_nextP_holds gg).1.2.2.2.1.
change (left (rewardRightLoopStep_next g) = run Skip (left (rewardRightLoopStep_measured g true))) in hn.
by rewrite (@run_skip _ (marginals_wf_statement ((rewardRightLoopStep_measuredP gg).1 true).1).1) in hn.
Qed.

Lemma rewardRightLoopStep_idle_partition g : rewardRightLoopStep_good g ->
  (fun s => left (rewardRightLoopStep_terminated g) s + left (rewardRightLoopStep_next g) s) = left g.
Proof.
move => gg;
  rewrite (rewardRightLoopStep_next_idle gg).
have h := (rewardRightLoopStep_measuredP gg).2.1;
  rewrite /sum_unary in h.
have e : (fun s => left (rewardRightLoopStep_terminated g) s + left (rewardRightLoopStep_measured g true) s) =
  (fun s => \sum_o left (rewardRightLoopStep_measured g o) s).
  by apply/funext => s;
  rewrite big_bool addrC.
by rewrite e.
Qed.

Lemma rewardRightLoopStep_exit_next_mass g : rewardRightLoopStep_good g -> raw_mass (rewardRightLoopStep_terminated g) + raw_mass (rewardRightLoopStep_next g) <= raw_mass g.
Proof.
move => gg.
have wt := rewardRightLoopStep_terminated_wf gg;
  have wn := (rewardRightLoopStep_nextP_holds gg).1.2.2.1.
have mt := (@marginals_mass_statement store store Hq Hq _ wt).1.
have mn := (@marginals_mass_statement store store Hq Hq _ wn).1.
have mg := (@marginals_mass_statement store store Hq Hq g gg).1.
rewrite - mt - mn - mg.
have rt := (marginals_wf_statement wt).1;
  have rn := (marginals_wf_statement wn).1.
have ma := @raw_mass_add store Hq _ _ rt.2.1 rn.2.1.
rewrite (rewardRightLoopStep_idle_partition gg) in ma;
  by rewrite - ma.
Qed.

Lemma rewardRightLoopStep_iter_good n g : rewardRightLoopStep_good g -> rewardRightLoopStep_good (iter n rewardRightLoopStep_next g).
Proof.
elim: n => [//|n IH gg];
  exact: rewardRightLoopStep_next_good (IH gg).
Qed.

Lemma rewardRightLoopStep_next_marginal g : rewardRightLoopStep_good g ->
  right (rewardRightLoopStep_next g) = run b (apply_kernel (M true) (right g)).
Proof.
move => gg.
have hn := (rewardRightLoopStep_nextP_holds gg).1.2.2.2.2.
have hm := ((rewardRightLoopStep_measuredP gg).1 true).2.
exact (eq_trans hn (congr1 (run b) hm)).
Qed.

Lemma rewardRightLoopStep_iter_marginal n g : rewardRightLoopStep_good g -> right (iter n rewardRightLoopStep_next g) = live_state (M true) b n (right g).
Proof.
move => gg;
  elim: n => [//|n IH].
by rewrite iterS (rewardRightLoopStep_next_marginal (rewardRightLoopStep_iter_good n gg)) /= IH.
Qed.

Lemma rewardRightLoopStep_terminated_iter_marginal n g : rewardRightLoopStep_good g ->
  right (rewardRightLoopStep_terminated (iter n rewardRightLoopStep_next g)) = apply_kernel (M false) (live_state (M true) b n (right g)).
Proof.
move => gg;
  have hm := ((rewardRightLoopStep_measuredP (rewardRightLoopStep_iter_good n gg)).1 false).2.
rewrite /rewardRightLoopStep_terminated hm (rewardRightLoopStep_iter_marginal n gg);
  reflexivity.
Qed.

Lemma rewardRightLoopStep_complement_step g : rewardRightLoopStep_good g ->
  (expect (embed (complement T)) (rewardRightLoopStep_terminated g) +
  expect (embed (complement A)) (rewardRightLoopStep_next g) <=
  expect (embed (complement A)) g)%E.
Proof.
move => gg;
  have wt := rewardRightLoopStep_terminated_wf gg;
  have wn := rewardRightLoopStep_next_good gg.
have ca := (effect_cost (complement_effect ea)).2.
have ct := (effect_cost (complement_effect et)).2.
rewrite /expect.
rewrite (bounded_expect_statement ct wt) (bounded_expect_statement ca wn) (bounded_expect_statement ca gg) - EFinD lee_fin.
rewrite (complement_reward et wt) (complement_reward ea wn) (complement_reward ea gg).
have mc := (rewardRightLoopStep_measuredP gg).2.2;
  rewrite big_bool/= in mc.
have bc := (rewardRightLoopStep_nextP_holds gg).2.
have wmid := ((rewardRightLoopStep_measuredP gg).1 true).1.
have mt := (@marginals_mass_statement store store Hq Hq _ wt).1.
have mm := (@marginals_mass_statement store store Hq Hq _ wmid).1.
have mg := (@marginals_mass_statement store store Hq Hq g gg).1.
have sp := (rewardRightLoopStep_measuredP gg).2.1.
have em : raw_mass (rewardRightLoopStep_terminated g) + raw_mass (rewardRightLoopStep_measured g true) = raw_mass g.
  have h := @raw_mass_add store Hq
    (left (rewardRightLoopStep_terminated g)) (left (rewardRightLoopStep_measured g true))
    (marginals_wf_statement wt).1.2.1 (marginals_wf_statement wmid).1.2.1.
  have ep : (fun s => left (rewardRightLoopStep_terminated g) s + left (rewardRightLoopStep_measured g true) s) = left g.
    apply/funext => s;
    have hp := congr1 (fun f : store -> 'End(Hq) => f s) sp.
    by move: hp;
    rewrite /sum_unary big_bool /= addrC.
  rewrite ep mt mm mg in h;
  exact: esym h.
have cb := (proj1 (complement_cost_order _ _ _ _)) bc.
have hsum := lerD (lexx (raw_mass (rewardRightLoopStep_terminated g) - reward_expect T (rewardRightLoopStep_terminated g))) cb.
apply: (le_trans hsum).
rewrite - em.
have hmc := lerD mc (lexx (raw_mass (rewardRightLoopStep_terminated g) + raw_mass (rewardRightLoopStep_measured g true) - reward_expect T (rewardRightLoopStep_terminated g) - reward_expect B (rewardRightLoopStep_measured g true) - reward_expect A g)).
have el : reward_expect A g + (raw_mass (rewardRightLoopStep_terminated g) + raw_mass (rewardRightLoopStep_measured g true) - reward_expect T (rewardRightLoopStep_terminated g) - reward_expect B (rewardRightLoopStep_measured g true) - reward_expect A g) =
  (raw_mass (rewardRightLoopStep_terminated g) - reward_expect T (rewardRightLoopStep_terminated g)) + (raw_mass (rewardRightLoopStep_measured g true) - reward_expect B (rewardRightLoopStep_measured g true)) by ring.
have er : reward_expect B (rewardRightLoopStep_measured g true) + reward_expect T (rewardRightLoopStep_terminated g) + (raw_mass (rewardRightLoopStep_terminated g) + raw_mass (rewardRightLoopStep_measured g true) - reward_expect T (rewardRightLoopStep_terminated g) - reward_expect B (rewardRightLoopStep_measured g true) - reward_expect A g) =
  raw_mass (rewardRightLoopStep_terminated g) + raw_mass (rewardRightLoopStep_measured g true) - reward_expect A g by ring.
by move: hmc;
  rewrite el er.
Qed.

End RewardRightLoopStep.

(* IndependentLoopStep *)

Lemma sum4_rearrange (a b c d : R) : a + d + (b + c) = (d + c) + (b + a).
Proof.
by ring.
Qed.

Section IndependentLoopStep.

Let H := Hq.
Let HK := Hjoint.
Variables (M N : bool -> kernel) (b1 b2 l1 l2 : command)
  (A B : @joint_observable).
Let J := independent_loop_pre M N A B.
Hypotheses (cm : complete_instrument M) (cn : complete_instrument N)
  (rl1 : loop_realizes l1 M b1) (rl2 : loop_realizes l2 N b2)
  (al1 : @ast l1) (al2 : @ast l2)
  (ea : effect A) (body : valid_rqpd B b1 b2 J).
Let eb := body.1.
Let ej := body.2.1.
Definition independentLoopStep_nextP g (h : @joint_state) : Prop :=
  exact_witness b1 b2 (independentLoopStep_measured M N g true true) h /\
  reward_expect B (independentLoopStep_measured M N g true true) <= reward_expect J h + raw_mass (independentLoopStep_measured M N g true true) - raw_mass h.
Definition independentLoopStep_next g := xget (fun _ : S * S => (0 : 'End(HK))) [set h|independentLoopStep_nextP g h].
Lemma independentLoopStep_nextP_holds g : state_wf g -> independentLoopStep_nextP g (independentLoopStep_next g).
Proof.
move => wg;
  rewrite /independentLoopStep_next;
  apply: xgetPex;
  exact: body.2.2 _ ((@independentLoopStep_measured_wf M N g true true wg)).
Qed.

Lemma independentLoopStep_next_wf g : state_wf g -> state_wf (independentLoopStep_next g).
Proof.
move => wg;
  exact: (independentLoopStep_nextP_holds wg).1.2.2.1.
Qed.

Definition independentLoopStep_terminated g := independentLoopStep_measured M N g false false.
Lemma independentLoopStep_terminated_wf g : state_wf g -> state_wf (independentLoopStep_terminated g).
Proof.
exact: (@independentLoopStep_measured_wf M N g false false).
Qed.

Lemma next_mass g (wg : state_wf g) : raw_mass (independentLoopStep_next g) = raw_mass (independentLoopStep_measured M N g true true).
Proof.
have wh := (independentLoopStep_nextP_holds wg).1.
rewrite - (marginals_mass_statement wh.2.2.1).1 wh.2.2.2.1.
have wl := (marginals_wf_statement wg).1.
have wm := (marginals_wf_statement ((@independentLoopStep_measured_wf M N g true true wg))).1.
rewrite (@body_dominated_mass M b1 l1 cm rl1 al1 _ _ wl wm (@measured_left M N cn g wg true true)).
exact: (marginals_mass_statement ((@independentLoopStep_measured_wf M N g true true wg))).1.
Qed.

Lemma independentLoopStep_exit_next_mass g (wg : state_wf g) : raw_mass (independentLoopStep_terminated g) + raw_mass (independentLoopStep_next g) <= raw_mass g.
Proof.
rewrite (next_mass wg) - (@mids_mass [the finType of (bool : Type)] [the finType of (bool : Type)] M N cm cn g wg) /independentLoopStep_terminated !(@measuredE M N g wg) !big_bool.
have p01 := raw_mass_ge0 (mid_wf (M false)(N true)wg).
have p10 := raw_mass_ge0 (mid_wf (M true)(N false)wg).
have h := lerD (lexx (raw_mass (mid (M false)(N false)wg) + raw_mass (mid (M true)(N true)wg))) (addr_ge0 p01 p10).
rewrite addr0 in h.
have e : raw_mass (mid (M false)(N false)wg) + raw_mass (mid (M true)(N true)wg) + (raw_mass (mid (M false)(N true)wg) + raw_mass (mid (M true)(N false)wg)) =
  (raw_mass (mid (M true)(N true)wg) + raw_mass (mid (M true)(N false)wg)) + (raw_mass (mid (M false)(N true)wg) + raw_mass (mid (M false)(N false)wg)) by exact: sum4_rearrange.
by rewrite e in h.
Qed.

Lemma next_left g (wg : state_wf g) : state_le (left (independentLoopStep_next g)) (unaryLoopCuts_next M b1 (left g)).
Proof.
rewrite /left (independentLoopStep_nextP_holds wg).1.2.2.2.1.
exact: run_mono (marginals_wf_statement ((@independentLoopStep_measured_wf M N g true true wg))).1 (apply_kernel_wf (M true)(marginals_wf_statement wg).1) (@measured_left M N cn g wg true true).
Qed.

Lemma next_right g (wg : state_wf g) : state_le (right (independentLoopStep_next g)) (unaryLoopCuts_next N b2 (right g)).
Proof.
rewrite /right (independentLoopStep_nextP_holds wg).1.2.2.2.2.
exact: run_mono (marginals_wf_statement ((@independentLoopStep_measured_wf M N g true true wg))).2 (apply_kernel_wf (N true)(marginals_wf_statement wg).2) (@measured_right M N cm g wg true true).
Qed.

Lemma reward_step g (wg : state_wf g) :
  reward_expect J g <= reward_expect A (independentLoopStep_terminated g) + reward_expect J (independentLoopStep_next g).
Proof.
have h := (independentLoopStep_nextP_holds wg).2;
  rewrite (next_mass wg) addrK in h.
have s1 := bounded_trace_summable (effect_cost (pair_effect (M false)(N false)ea)).2 wg.1 wg.2.1.
have s2 := bounded_trace_summable (effect_cost (pair_effect (M true)(N true)eb)).2 wg.1 wg.2.1.
have e : reward_expect J g = reward_expect A (independentLoopStep_terminated g) + reward_expect B (independentLoopStep_measured M N g true true).
  rewrite /reward_expect /J /independent_loop_pre.
  have ef : (fun st => \Tr ((kernel_pullback_left (M false)(kernel_pullback_right (N false)A)st + kernel_pullback_left (M true)(kernel_pullback_right (N true)B)st) \o g st)) = Summable.build s1 + Summable.build s2.
    by apply/funext => st;
    rewrite summableE comp_lfunDl linearD.
  rewrite ef summable_sumD raddfD.
  change (reward_expect (kernel_pullback_left (M false)(kernel_pullback_right (N false)A))g +
  reward_expect (kernel_pullback_left (M true)(kernel_pullback_right (N true)B))g =
  reward_expect A (independentLoopStep_terminated g) + reward_expect B (independentLoopStep_measured M N g true true)).
  rewrite (@pair_pairing (M false)(N false) A g ea wg)
  (@pair_pairing (M true)(N true) B g eb wg).
  by [].
rewrite e;
  exact: lerD (lexx _) h.
Qed.

End IndependentLoopStep.

(* RewardExitLimits *)

Section IndependentLoopConstruction.

Let H := Hq.
Let HK := Hjoint.
Variables (M N : bool -> kernel) (b1 b2 l1 l2 : command)
  (A B : @joint_observable).
Let J := independent_loop_pre M N A B.
Hypotheses (cm : complete_instrument M) (cn : complete_instrument N)
  (rl1 : loop_realizes l1 M b1) (rl2 : loop_realizes l2 N b2)
  (al1 : @ast l1) (al2 : @ast l2)
  (ea : effect A) (body : valid_rqpd B b1 b2 J).
Let ej := body.2.1.
Let exitf := @independentLoopStep_terminated M N.
Let step := @independentLoopStep_next M N b1 b2 A B.
Let gwf (g : @joint_state)(wg : state_wf g) := wg.
Let sg := @independentLoopStep_next_wf M N b1 b2 A B body.
Let ew := @independentLoopStep_terminated_wf M N.
Let ms := @independentLoopStep_exit_next_mass M N b1 b2 l1 A B cm cn rl1 al1 body.
Let cuts := @positiveExitLimits_cut [the countType of (S * S)%type] HK exitf step.
Lemma iter_wf n g : state_wf g -> state_wf (iter n step g).
Proof.
elim: n => [//|n IH wg];
  rewrite iterS;
  exact: sg (IH wg).
Qed.

Lemma iter_left n g (wg : state_wf g) :
  state_le (left (iter n step g)) (iter n (@unaryLoopCuts_next M b1)(left g)).
Proof.
elim: n => [s|n IH];
  first exact: lexx.
rewrite !iterS.
apply: (state_trans (@next_left M N b1 b2 A B cn body _ (iter_wf n wg))).
exact: (@next_mono M b1 _ _ (marginals_wf_statement (iter_wf n wg)).1 (unary_iter_wf M b1 n (marginals_wf_statement wg).1) IH).
Qed.

Lemma iter_right n g (wg : state_wf g) :
  state_le (right (iter n step g)) (iter n (@unaryLoopCuts_next N b2)(right g)).
Proof.
elim: n => [s|n IH];
  first exact: lexx.
rewrite !iterS.
apply: (state_trans (@next_right M N b1 b2 A B cm body _ (iter_wf n wg))).
exact: (@next_mono N b2 _ _ (marginals_wf_statement (iter_wf n wg)).2 (unary_iter_wf N b2 n (marginals_wf_statement wg).2) IH).
Qed.

Lemma cuts_left n g (wg : state_wf g) :
  state_le (left (cuts n g)) (@unaryLoopCuts_cut M b1 n (left g)).
Proof.
elim: n g wg => [g wg s|n IH g wg s].
- have [zl _] := @marginals_zero S S H H.
  change (marginal_left (fun _ : S * S => (0 : 'End(HK)))s ⊑ 0).
  by rewrite zl.
- have wn := sg wg.
  have wc := @positiveExitLimits_cut_wf _ _ state_wf exitf step gwf sg ew ms n (step g)wn.
  have [ml _] := @marginals_add S S H H _ _ (ew wg).2.1 wc.2.1.
  change (marginal_left (fun st => exitf g st + cuts n (step g)st)s ⊑ exit M (left g)s + unaryLoopCuts_cut M b1 n (unaryLoopCuts_next M b1 (left g))s).
  rewrite ml;
    apply: levD.
  + exact: (@measured_left M N cn g wg false false s).
  + apply: (le_trans (IH _ wn s)).
    exact (@cut_mono M b1 n _ _ (marginals_wf_statement wn).1 (@unaryLoopCuts_next_wf M b1 _ (marginals_wf_statement wg).1) (@next_left M N b1 b2 A B cn body g wg) s).
Qed.

Lemma cuts_right n g (wg : state_wf g) :
  state_le (right (cuts n g)) (@unaryLoopCuts_cut N b2 n (right g)).
Proof.
elim: n g wg => [g wg s|n IH g wg s].
- have [_ zr] := @marginals_zero S S H H.
  change (marginal_right (fun _ : S * S => (0 : 'End(HK)))s ⊑ 0).
  by rewrite zr.
- have wn := sg wg.
  have wc := @positiveExitLimits_cut_wf _ _ state_wf exitf step gwf sg ew ms n (step g)wn.
  have [_ mr] := @marginals_add S S H H _ _ (ew wg).2.1 wc.2.1.
  change (marginal_right (fun st => exitf g st + cuts n (step g)st)s ⊑ exit N (right g)s + unaryLoopCuts_cut N b2 n (unaryLoopCuts_next N b2 (right g))s).
  rewrite mr;
    apply: levD.
  + exact: (@measured_right M N cm g wg false false s).
  + apply: (le_trans (IH _ wn s)).
    exact: (@cut_mono N b2 n _ _ (marginals_wf_statement wn).2 (@unaryLoopCuts_next_wf N b2 _ (marginals_wf_statement wg).2) (@next_right M N b1 b2 A B cm body g wg) s).
Qed.

Definition out g (wg : state_wf g) := @output _ _ state_wf exitf step gwf sg ew ms g wg.
Lemma out_wf g (wg : state_wf g) : state_wf (out wg).
Proof.
exact: output_wf.
Qed.

Lemma out_left g (wg : state_wf g) : state_le (left (out wg))(run l1 (left g)).
Proof.
move => s;
  have hc := @output_cvg _ _ state_wf exitf step gwf sg ew ms g wg.
have hleft : (left_summable (state_of_wf (@positiveExitLimits_cut_wf _ _ state_wf exitf step gwf sg ew ms n g wg))s) @[n-->\oo] --> left_summable (out wg)s.
  apply: summableE_cvg;
  apply: continuous_cvg _ hc;
  exact: left_summable_continuous.
apply: (closed_cvg _ (@closed_lef H (run l1 (left g)s)) _ _ hleft).
apply: nearW => n;
  rewrite left_summableE.
exact: le_trans (cuts_left n wg s) (@cut_run_le M b1 l1 cm rl1 n _ (marginals_wf_statement wg).1 s).
Qed.

Lemma out_right g (wg : state_wf g) : state_le (right (out wg))(run l2 (right g)).
Proof.
move => s;
  have hc := @output_cvg _ _ state_wf exitf step gwf sg ew ms g wg.
have hright : (right_summable (state_of_wf (@positiveExitLimits_cut_wf _ _ state_wf exitf step gwf sg ew ms n g wg))s) @[n-->\oo] --> right_summable (out wg)s.
  apply: summableE_cvg;
  apply: continuous_cvg _ hc;
  exact: right_summable_continuous.
apply: (closed_cvg _ (@closed_lef H (run l2 (right g)s)) _ _ hright).
apply: nearW => n;
  rewrite right_summableE.
exact: le_trans (cuts_right n wg s) (@cut_run_le N b2 l2 cn rl2 n _ (marginals_wf_statement wg).2 s).
Qed.

Lemma independentLoopConstruction_live_mass_cvg g (wg : state_wf g) : (raw_mass (iter n step g)) @[n-->\oo] -->0.
Proof.
have ha := @unaryAstLoops_live_mass_cvg M b1 l1 cm rl1 al1 _ (marginals_wf_statement wg).1.
apply/cvgrPdist_lt => e epos.
move: ha => /cvgrPdist_lt/(_ e epos).
apply: filterS => n hn.
have pp := @raw_mass_ge0 [the countType of (S * S)%type] HK _ (iter_wf n wg).
rewrite sub0r normrN (ger0_norm pp).
apply: (le_lt_trans _ hn).
have pu := @raw_mass_ge0 S H _ (unary_iter_wf M b1 n (marginals_wf_statement wg).1).
rewrite (@iter_live M b1 n _) in pu.
rewrite sub0r normrN (ger0_norm pu).
rewrite - (marginals_mass_statement (iter_wf n wg)).1 - iter_live.
exact: state_le_mass (marginals_wf_statement (iter_wf n wg)).1 (unary_iter_wf M b1 n (marginals_wf_statement wg).1) (iter_left n wg).
Qed.

Lemma out_reward g (wg : state_wf g) : reward_expect J g <= reward_expect A (out wg).
Proof.
exact: (@output_reward _ _ state_wf exitf step gwf sg ew ms J A ej ea (@reward_step M N b1 b2 l1 A B cm cn rl1 al1 ea body) g wg (independentLoopConstruction_live_mass_cvg wg)).
Qed.

End IndependentLoopConstruction.

Lemma rqpd_consequence_statement :
  forall G A A' B B' c1 c2,
  effect A -> effect B -> (forall st, A st ⊑ A' st) ->
  (forall st, B' st ⊑ B st) -> rqpd_under G A' c1 c2 B' -> rqpd_under G A c1 c2 B.
Proof.
move => G A A' B B' c1 c2 ea eb pre post [ea' [eb' v]].
split;
  first exact: ea.
split;
  first exact: eb.
move => g wg gg;
  have [out [ew cost]] := v g wg gg.
exists out;
  split;
  first exact: ew.
have h1 := effect_reward_order ea ea' wg pre.
have h2 := effect_reward_order eb' eb ew.2.2.1 post.
exact: (le_trans (le_trans h1 cost) (lerD (lerD h2 (lexx _)) (lexx _))).
Qed.

Lemma rqpd_channel_backward_statement :
  forall A c1 c2,
  effect A -> ast c1 -> ast c2 -> valid_rqpd (joint_wp c1 c2 A) c1 c2 A.
Proof.
move => A c1 c2 ea ac1 ac2;
  have ewpa := joint_wp_effect c1 c2 ea.
split;
  first exact: ewpa.
split;
  first exact: ea.
move => g wg;
  pose out := joint_run c1 c2 g.
have ew := joint_witness_sub ac1 ac2 wg.
exists out;
  split;
  first exact: ew.
have eq : reward_expect (joint_wp c1 c2 A) g = reward_expect A out.
  have h := @joint_wp_duality_statement c1 c2 A g (effect_cost ea).2 wg.
  move: h;
  rewrite /expect (bounded_expect_statement (effect_cost ewpa).2 wg)
  (bounded_expect_statement (effect_cost ea).2 ew.2.2.1).
  move => ee;
  exact: EFin_inj ee.
have mass : mass out = mass g.
  have [ml _] := @marginals_mass_statement _ _ Hq Hq out ew.2.2.1.
  have [wl wr] := @marginals_wf_statement _ _ Hq Hq g wg.
  rewrite - ml ew.2.2.2.1 (ac1 _ wl).
  exact: (@marginals_mass_statement _ _ Hq Hq g wg).1.
by rewrite eq mass addrK.
Qed.

Lemma rqpd_channel_left_statement :
  forall A c,
  effect A -> ast c -> valid_rqpd (joint_wp c Skip A) c Skip A.
Proof.
move => A c ea ac;
  exact: rqpd_channel_backward_statement A c Skip ea ac (@skip_ast).
Qed.

Lemma rqpd_channel_right_statement :
  forall A c,
  effect A -> ast c -> valid_rqpd (joint_wp Skip c A) Skip c A.
Proof.
move => A c ea ac;
  exact: rqpd_channel_backward_statement A Skip c ea (@skip_ast) ac.
Qed.

(* SequenceRules *)

Lemma rqpd_sequence_statement :
  forall A B T c1 c2 d1 d2,
  valid_rqpd A c1 c2 B -> valid_rqpd B d1 d2 T ->
  valid_rqpd A (Sequence c1 d1) (Sequence c2 d2) T.
Proof.
move => A B T c1 c2 d1 d2 [ea [eb v]] [_ [et w]].
split;
  first exact: ea.
split;
  first exact: et.
move => g wg;
  have [mid [em cm]] := v g wg.
have [out [eo co]] := w mid em.2.2.1.
exists out;
  split;
  first exact: (compose_witness wg em eo).
have h := lerD co (lexx (mass g - mass mid)).
have er : reward_expect T out + mass mid - mass out +
  (mass g - mass mid) =
  reward_expect T out + mass g - mass out by ring.
have el : reward_expect B mid + (mass g - mass mid) =
  reward_expect B mid + mass g - mass mid by ring.
rewrite er el in h;
  exact: le_trans cm h.
Qed.

Lemma rqpd_sequence_side_statement :
  forall G D A B T c1 c2 d1 d2,
  rqpd_under G A c1 c2 B -> rqpd_under D B d1 d2 T -> coupling_entails G D c1 c2 ->
  rqpd_under G A (Sequence c1 d1) (Sequence c2 d2) T.
Proof.
move => G D A B T c1 c2 d1 d2 [ea [eb v]] [_ [et w]] ent.
split;
  first exact: ea.
split;
  first exact: et.
move => g wg sg;
  have [mid [em cm]] := v g wg sg.
have sm := ent g mid wg sg em.
have [out [eo co]] := w mid em.2.2.1 sm.
exists out;
  split;
  first exact: (compose_witness wg em eo).
have h := lerD co (lexx (mass g - mass mid)).
have er : reward_expect T out + mass mid - mass out +
  (mass g - mass mid) =
  reward_expect T out + mass g - mass out by ring.
have el : reward_expect B mid + (mass g - mass mid) =
  reward_expect B mid + mass g - mass mid by ring.
rewrite er el in h;
  exact: le_trans cm h.
Qed.

(* StructuralRulesProofs *)

Lemma rqpd_skip_statement :
  forall A, effect A -> valid_rqpd A Skip Skip A.
Proof.
move => A eA;
  split => //;
  split => // g wg.
exists g;
  split;
  first exact: skip_witness wg.
by rewrite addrK.
Qed.

Lemma rqpd_weaken_statement :
  forall G D A B c1 c2,
  side_implies D G -> rqpd_under G A c1 c2 B -> rqpd_under D A c1 c2 B.
Proof.
move => G D A B c1 c2 implies [ea [eb valid]].
split;
  first exact: ea.
split;
  first exact: eb.
move => g wg dg;
  exact: valid g wg (implies g dg).
Qed.

(* RewardConvex *)

Lemma rqpd_convex_pre_statement :
  forall (O : finType) G
  (w : O -> R) (A : O -> joint_observable) B c1 c2,
  (forall o, 0 <= w o) -> \sum_o w o = 1 ->
  (forall o, rqpd_under G (A o) c1 c2 B) ->
  rqpd_under G (fun st => \sum_o (w o)%:C *: A o st) c1 c2 B.
Proof.
move => O G w A B c1 c2 w0 sw allv.
have inhabit : exists o : O, True.
  case: (pselect (exists o : O, True)) => [yes|no];
  first exact: yes.
  have zz : \sum_o w o = 0.
  apply: big1 => o _;
  exfalso;
  apply: no;
  by exists o.
  have e : (0 : R) = 1 := eq_trans (esym zz) sw.
  by move/eqP : e;
  rewrite eq_sym oner_eq0.
have [o0 _] := inhabit.
have [_ [eb _]] := allv o0.
have ea o := (allv o).1.
split;
  first exact: effect_convex w0 sw ea.
split;
  first exact: eb.
move => g wg gg.
have [o _ best] := @arg_maxP _ _ O o0 predT (fun o => reward_expect (A o) g) isT.
have [out [ew cost]] := (allv o).2.2 g wg gg.
exists out;
  split;
  first exact: ew.
apply: (le_trans (y := reward_expect (A o) g));
  last exact: cost.
rewrite /reward_expect (reward_observable_finite w ea wg).
have hh : \sum_i w i * Re (sum (fun st => \Tr (A i st \o g st))) <=
  \sum_i w i * Re (sum (fun st => \Tr (A o st \o g st))).
  apply: ler_sum => i _;
  apply: ler_wpM2l;
  first exact: w0.
  exact: best i isT.
by move: hh;
  rewrite - mulr_suml sw mul1r.
Qed.

(* CalculusBridges *)

Lemma rqpd_under_from_valid G A B c1 c2 :
  @valid_rqpd A c1 c2 B -> rqpd_under G A c1 c2 B.
Proof.
move => [ea [eb v]].
split;
  first exact: ea.
split;
  first exact: eb.
move => g wg _;
  exact: v g wg.
Qed.

Lemma rqpd_valid_from_under A B c1 c2 :
  @rqpd_under true_side A c1 c2 B -> valid_rqpd A c1 c2 B.
Proof.
move => [ea [eb v]].
split;
  first exact: ea.
split;
  first exact: eb.
move => g wg;
  exact: v g wg I.
Qed.

(* FiniteFrame *)

Section FiniteFrame.

Context {H K V W : chsType}.
Let Active := @default_tchsType H K.
Let Frame := @default_tchsType V W.
Let Full := @default_tchsType (@default_tchsType H V) (@default_tchsType K W).
Lemma separable_frame_statement :
  forall
  (U : 'FGI((tensor_space (tensor_space H K) (tensor_space V W)),(tensor_space (tensor_space H V) (tensor_space K W)))) (G : 'End((tensor_space H K)) -> Prop) (E : 'QO(H)) (F : 'QO(K))
  (Efull : 'End(tensor_space H V) -> 'End(tensor_space H V))
  (Ffull : 'End(tensor_space K W) -> 'End(tensor_space K W))
  (A B : 'End((tensor_space H K))) (Cframe : 'End((tensor_space V W))),
  frame_identification U -> Cframe \is obslf -> matrix_reward_valid_under G E F A B ->
  (forall x, Efull x = tensor_map E (\:1 : 'SO(V)) x) ->
  (forall x, Ffull x = tensor_map F (\:1 : 'SO(W)) x) ->
  forall x : 'End((tensor_space (tensor_space H V) (tensor_space K W))), x \is denlf -> frame_separable U G x ->
  exists y, matrix_exact
    (Efull (@ptracef2 (H ⊗d V) (H ⊗d V) (K ⊗d W) (tensor_space (tensor_space H V) (tensor_space K W)) (tensor_space (tensor_space H V) (tensor_space K W)) x))
    (Ffull (@ptracef1 (H ⊗d V) (K ⊗d W) (K ⊗d W) (tensor_space (tensor_space H V) (tensor_space K W)) (tensor_space (tensor_space H V) (tensor_space K W)) x)) y /\
    Re (\Tr (framed_operator U A Cframe \o x)) <=
    Re (\Tr (framed_operator U B Cframe \o y)) + Re (\Tr x) - Re (\Tr y).
Proof.
move => U G E F Efull Ffull A B Cframe fid ec [ea [eb av]] eE eF x dx [O [a [b [dab ex]]]].
have [out po] := choice (fun (o : O) => av (a o) (dab o).1 (dab o).2.2).
pose y := \sum_o framed_operator U (out o) (b o).
have mt o : \Tr(out o) <= \Tr(a o).
  have t := qo_trlfE E (ptrace_left_positive (denlf_psd (dab o).1)).
  rewrite (trlf_ptrace2f (out o)) (po o).1.2.1.
  by rewrite - (trlf_ptrace2f (a o)) in t.
have ym : \Tr y <= \Tr x.
  rewrite /y ex !linear_sum/=.
  under eq_bigr do rewrite - /(frame U _ _) frame_trace.

  apply: ler_sum => o _;
  rewrite - /(frame U _ _) frame_trace;
  exact (ler_wpM2r (psdlf_trlf (denlf_psd (dab o).2.1)) (mt o)).
have dy : y \is denlf.
  apply/denlfP;
  split;
  last exact: le_trans ym (denlf_trlf dx).
  rewrite psdlfE;
  apply: sumv_ge0 => o _;
  rewrite - psdlfE.
  exact: frame_positive (denlf_psd (po o).1.1) (denlf_psd (dab o).2.1).
exists y;
  split.
  split;
  first exact: dy.
  split.
- rewrite /y ex eE !linear_sum/=.
    under eq_bigr do rewrite - /(mapL U _ _) (frame_left fid) /mapR.
    under [RHS]eq_bigr do rewrite - /(mapL U _ _) (frame_left fid) /mapR tenso_apply soE.
    apply: eq_bigr => o _;
    by rewrite (po o).1.2.1.
- rewrite /y ex eF !linear_sum/=.
    under eq_bigr do rewrite - /(mapRL U _ _) (frame_right fid) /mapRR.
    under [RHS]eq_bigr do rewrite - /(mapRL U _ _) (frame_right fid) /mapRR tenso_apply soE.
    apply: eq_bigr => o _;
    by rewrite (po o).1.2.2.
  rewrite /y ex !linear_sumr/= !linear_sum/= - !big_split.
  apply: ler_sum => o _.
  rewrite - !/(frame U _ _) !frame_pairing !frame_trace.
  have tb := psdlf_trlf (denlf_psd (dab o).2.1).
  have tc := trace_pos ec (denlf_psd (dab o).2.1).
  rewrite !Re_mul_real ?(ger0_real tb) ?(ger0_real tc)//.
  apply: (@weighted_reward (Re (\Tr(A \o a o))) (Re (\Tr(B \o out o)))
  (Re (\Tr(a o))) (Re (\Tr(out o)))
  (Re (\Tr(Cframe \o b o))) (Re (\Tr(b o))) (po o).2).
- by move: mt => /(_ o);
    rewrite lecE/= => /andP[_].
- by move: tc;
    rewrite lecE/= => /andP[_].
- have h := trace_upper ec (denlf_psd (dab o).2.1).
  by move: h;
    rewrite lecE/= => /andP[_].
Qed.

End FiniteFrame.

(* CountableFrameReward *)

Section CountableFrameReward.

Context {H K V W : chsType}.
Let Active := @default_tchsType H K.
Let Frame := @default_tchsType V W.
Let Full := @default_tchsType (@default_tchsType H V) (@default_tchsType K W).
Lemma cq_separable_frame_statement :
  forall
  (U : 'FGI((tensor_space (tensor_space H K) (tensor_space V W)),(tensor_space (tensor_space H V) (tensor_space K W))))
  (G : ((store * store)%type -> 'End((tensor_space H K))) -> Prop)
  (E : semType store store H H) (F : semType store store K K)
  (Efull : semType store store (tensor_space H V) (tensor_space H V))
  (Ffull : semType store store (tensor_space K W) (tensor_space K W))
  (A B : (store * store)%type -> 'End((tensor_space H K))) (Cframe : 'End((tensor_space V W))),
  frame_identification U -> Cframe \is obslf -> cq_active_reward_valid G E F A B ->
  (forall s t x, Efull s t x = tensor_map (E s t) (\:1 : 'SO(V)) x) ->
  (forall s t x, Ffull s t x = tensor_map (F s t) (\:1 : 'SO(W)) x) ->
  forall g : (store * store)%type -> 'End((tensor_space (tensor_space H V) (tensor_space K W))),
  state_wf g -> cq_frame_decomposition U G g ->
  exists out, exact_coupling
    (apply_kernel Efull
      (@marginal_left store store (H ⊗d V) (K ⊗d W) g))
    (apply_kernel Ffull
      (@marginal_right store store (H ⊗d V) (K ⊗d W) g)) out /\
    cq_frame_reward (fun st => framed_operator U (A st) Cframe) g <=
    cq_frame_reward (fun st => framed_operator U (B st) Cframe) out +
      mass g - mass out.
Proof.
move => U G E F Efull Ffull A B Cframe fid ec [eab av] eE eF g wg [O [a [b [dab [sm [mb eg]]]]]].
pose wa := fun o => (dab o).1.
pose db := fun o => (dab o).2.1.
have [r pr] := choice (fun (o : O) => av (a o)(wa o)(dab o).2.2).
pose er := fun o => (pr o).1.
pose wr := fun o => (er o).2.2.1.
pose d := @result O [the countType of(S * S)%type] H K V W U a b wa db sm.
have ed : g = (d : (S * S)%type -> 'End(Full)).
  apply/funext => st;
  rewrite eg /d resultE;
  by [].
pose sr := @out_weight_summable O S H K V W E F a r b wa db er sm.
pose z := @result O [the countType of(S * S)%type] H K V W U r b wr db sr.
exists z;
  split.
- rewrite ed;
    exact (@full_exact O S H K V W U fid E F Efull Ffull eE eF a r b wa db er sm mb).
- pose ai := fun (o : O)(st : S * S) => frame U (a o st)(b o).
  pose ri := fun (o : O)(st : S * S) => frame U (r o st)(b o).
  have wai o : state_wf (ai o) := frame_wf U (wa o)(db o).
  have wri o : state_wf (ri o) := frame_wf U (wr o)(db o).
  have sai : summable (fun o => Summable.build(wai o).2.1).
    exact (@frameSeries_packed_summable O [the countType of(S * S)%type] H K V W U a b wa db sm).
  have sri : summable (fun o => Summable.build(wri o).2.1).
    exact (@frameSeries_packed_summable O [the countType of(S * S)%type] H K V W U r b wr db sr).
  pose ea := fun st => (eab st).1.
  pose eb := fun st => (eab st).2.
  have eaf st : frame U (A st)Cframe \is obslf := frame_effect U (ea st)ec.
  have ebf st : frame U (B st)Cframe \is obslf := frame_effect U (eb st)ec.
  pose p := fun o => Re (sum (fun st => \Tr(frame U (A st)Cframe \o ai o st))).
  pose q := fun o => Re (sum (fun st => \Tr(frame U (B st)Cframe \o ri o st))).
  pose m := fun o => raw_mass (a o) * Re (\Tr(b o)).
  pose n := fun o => raw_mass (r o) * Re (\Tr(b o)).
  have sp : summable p := @reward_summable O [the countType of(S * S)%type] Full ai (fun o => (wai o).2.1) sai _ eaf.
  have sq : summable q := @reward_summable O [the countType of(S * S)%type] Full ri (fun o => (wri o).2.1) sri _ ebf.
  have ep : cq_frame_reward (fun st => frame U (A st)Cframe)g = sum p.
    exact (@reward_series O [the countType of(S * S)%type] Full ai (fun o => (wai o).2.1) sai _ eaf g wg.2.1 eg).
  have eq : cq_frame_reward (fun st => frame U (B st)Cframe)z = sum q.
    have wz : state_wf z.
    exact (@frameCoupling_output_wf O S H K V W U E F a r b wa db er sm mb).
    apply: (@reward_series O [the countType of(S * S)%type] Full ri (fun o => (wri o).2.1) sri _ ebf z wz.2.1).
    move => st;
    exact: resultE.
  have em : mass g = sum m.
    rewrite ed /d;
    exact: result_mass.
  have en : mass z = sum n.
    exact: result_mass.
  rewrite ep eq em en.
  have sn : summable n := sr.
  have sqmn : summable (fun o => q o + m o - n o) := summable_funD (summable_funD sq sm) (summable_funN sn).
  rewrite - (real_sum_add sq sm) - (real_sum_sub (summable_funD sq sm)sn).
  apply: (@real_series_le O p (fun o => q o + m o - n o) sp sqmn) => o.
  rewrite /p /q /ai /ri (frame_reward U ea ec (wa o)(db o)) (frame_reward U eb ec (wr o)(db o)).
  apply: (@weighted_reward _ _ _ _ _ _ (pr o).2).
  + exact: (@out_mass_le O S H K E F a r wa er o).
  + move: (trace_pos ec (denlf_psd (db o)));
      by rewrite lecE/= => /andP[_].
  + move: (trace_upper ec (denlf_psd (db o)));
      by rewrite lecE/= => /andP[_].
Qed.

End CountableFrameReward.

(* RewardCases *)

Lemma rqpd_case_coupled_statement :
  forall (O : finType) G
  (M N : O -> semantics.kernel) (b1 b2 : O -> command) c1 c2 A B T,
  complete_instrument M -> complete_instrument N ->
  case_realizes c1 M b1 -> case_realizes c2 N b2 -> effect A -> effect T ->
  reward_measurement_property G M N A B ->
  (forall o, valid_rqpd (B o) (b1 o) (b2 o) T) -> rqpd_under G A c1 c2 T.
Proof.
move => O G M N b1 b2 c1 c2 A B T cm cn rc1 rc2 ea et meas branches.
split;
  first exact: ea.
split;
  first exact: et.
move => g wg Gg.
have [mid [hm hc]] := meas g wg Gg.
pose post o (h : @joint_state) :=
  exact_witness (b1 o) (b2 o) (mid o) h /\
  reward_expect (B o) (mid o) <= reward_expect T h + raw_mass (mid o) - raw_mass h.
pose out o := xget (fun _ : store * store => (0 : 'End(Hjoint))) [set h | post o h].
have ho o : post o (out o).
  rewrite /out;
  apply: xgetPex;
  exact: (branches o).2.2 _ (hm o).2.2.1.
have wo o := (ho o).1.2.2.1.
exists (fun st => \sum_o out o st);
  split.
- have wl := @run_preserves_state_statement c1 _ (marginals_wf_statement wg).1.
  have wr := @run_preserves_state_statement c2 _ (marginals_wf_statement wg).2.
  rewrite (rc1 _ (marginals_wf_statement wg).1) in wl.
  rewrite (rc2 _ (marginals_wf_statement wg).2) in wr.
  have ec o : exact_coupling
    (run (b1 o) (apply_kernel (M o) (left g)))
    (run (b2 o) (apply_kernel (N o) (right g))) (out o).
    have he := (ho o).1;
    by rewrite - (hm o).2.2.2.1 - (hm o).2.2.2.2.
  have hf := finite_exact_coupling ec wl wr.
  have hl := rc1 _ (marginals_wf_statement wg).1;
    have hr := rc2 _ (marginals_wf_statement wg).2.
  rewrite /sum_unary in hl hr;
    by rewrite - hl - hr in hf.
- change (reward_expect T (fun st => \sum_o out o st) + raw_mass g - raw_mass (fun st => \sum_o out o st) >= reward_expect A g).
  apply: (le_trans hc).
  have hs : \sum_o reward_expect (B o) (mid o) <=
    \sum_o (reward_expect T (out o) + raw_mass (mid o) - raw_mass (out o)).
    apply: ler_sum => o _;
    exact: (ho o).2.
  have mm := @measurement_mass_sum O M g mid cm wg (fun o => (hm o).2.2.1) (fun o => (hm o).2.2.2.1).
  rewrite sumrB big_split mm - (raw_mass_finite (fun o => (wo o).2.1)) in hs.
  rewrite /reward_expect (reward_finite et wo);
    exact: hs.
Qed.

Lemma rqpd_case_left_statement :
  forall (O : finType)
  (M : O -> semantics.kernel) (body : O -> command) c d A B T,
  complete_instrument M -> case_realizes c M body -> effect A -> effect T ->
  reward_measurement_left M A B ->
  (forall o, valid_rqpd (B o) (body o) d T) -> valid_rqpd A c d T.
Proof.
move => O M b c d A B T cm rc ea et meas branches.
have [oi _] := complete_instrument_inhabited cm.
split;
  first exact: ea.
split;
  first exact: et.
move => g wg.
have [mid [hm [total hc]]] := meas g wg.
pose post o (h : @joint_state) :=
  exact_witness (b o) d (mid o) h /\
  reward_expect (B o) (mid o) <= reward_expect T h + raw_mass (mid o) - raw_mass h.
pose out o := xget (fun _ : store * store => (0 : 'End(Hjoint))) [set h | post o h].
have ho o : post o (out o).
  rewrite /out;
  apply: xgetPex;
  exact: (branches o).2.2 _ (hm o).1.
have wo o := (ho o).1.2.2.1.
have er : (fun s => \sum_o run d (right (mid o)) s) = run d (right g).
  have h := @run_finite O d (fun o => right (mid o)) (fun o => (marginals_wf_statement (hm o).1).2).
  change (run d (sum_unary (fun o => right (mid o))) = (fun s => \sum_o run d (right (mid o)) s)) in h.
  by rewrite total in h;
  symmetry.
exists (fun st => \sum_o out o st);
  split.
- have wl := @run_preserves_state_statement c _ (marginals_wf_statement wg).1.
  have wr := @run_preserves_state_statement d _ (marginals_wf_statement wg).2.
  rewrite (rc _ (marginals_wf_statement wg).1) in wl.
  rewrite - er in wr.
  have ec o : exact_coupling (run (b o) (apply_kernel (M o) (left g))) (run d (right (mid o))) (out o).
    have he := (ho o).1;
    by rewrite - (hm o).2.
  have hf := finite_exact_coupling ec wl wr.
  have hr := rc _ (marginals_wf_statement wg).1;
    rewrite /sum_unary in hr.
  by rewrite - hr er in hf.
- change (reward_expect T (fun st => \sum_o out o st) + raw_mass g - raw_mass (fun st => \sum_o out o st) >= reward_expect A g).
  apply: (le_trans hc).
  have hs : \sum_o reward_expect (B o) (mid o) <=
    \sum_o (reward_expect T (out o) + raw_mass (mid o) - raw_mass (out o)).
    apply: ler_sum => o _;
    exact: (ho o).2.
  have mm : \sum_o raw_mass (mid o) = raw_mass g.
    exact: @measurement_mass_sum O M g mid cm wg (fun o => (hm o).1) (fun o => (hm o).2).
  rewrite sumrB big_split mm - (raw_mass_finite (fun o => (wo o).2.1)) in hs.
  rewrite /reward_expect (reward_finite et wo);
    exact: hs.
Qed.

Lemma rqpd_case_right_statement :
  forall (O : finType)
  (M : O -> semantics.kernel) (body : O -> command) c d A B T,
  complete_instrument M -> case_realizes d M body -> effect A -> effect T ->
  reward_measurement_right M A B ->
  (forall o, valid_rqpd (B o) c (body o) T) -> valid_rqpd A c d T.
Proof.
move => O M b c d A B T cm rc ea et meas branches.
have [oi _] := complete_instrument_inhabited cm.
split;
  first exact: ea.
split;
  first exact: et.
move => g wg.
have [mid [hm [total hc]]] := meas g wg.
pose post o (h : @joint_state) :=
  exact_witness c (b o) (mid o) h /\
  reward_expect (B o) (mid o) <= reward_expect T h + raw_mass (mid o) - raw_mass h.
pose out o := xget (fun _ : store * store => (0 : 'End(Hjoint))) [set h | post o h].
have ho o : post o (out o).
  rewrite /out;
  apply: xgetPex;
  exact: (branches o).2.2 _ (hm o).1.
have wo o := (ho o).1.2.2.1.
have er : (fun s => \sum_o run c (left (mid o)) s) = run c (left g).
  have h := @run_finite O c (fun o => left (mid o)) (fun o => (marginals_wf_statement (hm o).1).1).
  change (run c (sum_unary (fun o => left (mid o))) = (fun s => \sum_o run c (left (mid o)) s)) in h.
  by rewrite total in h;
  symmetry.
exists (fun st => \sum_o out o st);
  split.
- have wl := @run_preserves_state_statement c _ (marginals_wf_statement wg).1.
  have wr := @run_preserves_state_statement d _ (marginals_wf_statement wg).2.
  rewrite (rc _ (marginals_wf_statement wg).2) in wr.
  rewrite - er in wl.
  have ec o : exact_coupling (run c (left (mid o))) (run (b o) (apply_kernel (M o) (right g))) (out o).
    have he := (ho o).1;
    by rewrite - (hm o).2.
  have hf := finite_exact_coupling ec wl wr.
  have hr := rc _ (marginals_wf_statement wg).2;
    rewrite /sum_unary in hr.
  by rewrite er - hr in hf.
- change (reward_expect T (fun st => \sum_o out o st) + raw_mass g - raw_mass (fun st => \sum_o out o st) >= reward_expect A g).
  apply: (le_trans hc).
  have hs : \sum_o reward_expect (B o) (mid o) <=
    \sum_o (reward_expect T (out o) + raw_mass (mid o) - raw_mass (out o)).
    apply: ler_sum => o _;
    exact: (ho o).2.
  have mm : \sum_o raw_mass (mid o) = raw_mass g.
    have ws o := (marginals_wf_statement (hm o).1).1.
    have hmass := @raw_mass_finite O store Hq (fun o => left (mid o)) (fun o => (ws o).2.1).
    change (raw_mass (sum_unary (fun o => left (mid o))) = \sum_o raw_mass (left (mid o))) in hmass.
    rewrite total in hmass.
    have em o := (@marginals_mass_statement store store Hq Hq _ (hm o).1).1.
    rewrite (@marginals_mass_statement store store Hq Hq g wg).1 in hmass.
    by rewrite (eq_bigr (fun o => raw_mass (mid o)) (fun o _ => em o)) in hmass;
    symmetry.
  rewrite sumrB big_split mm - (raw_mass_finite (fun o => (wo o).2.1)) in hs.
  rewrite /reward_expect (reward_finite et wo);
    exact: hs.
Qed.

(* FiniteLoopAgreement *)

Lemma finite_loop_agreement_statement :
  forall (H K : chsType)
  (M : 'QM(bool;H)) (N : 'QM(bool;K)) (E : 'QO(H)) (F : 'QO(K))
  (g : 'End(tensor_space H K)), g \is denlf ->
  let rho := @ptracef2 H H K (H ⊗d K) (H ⊗d K) g in
  let sigma := @ptracef1 H K K (H ⊗d K) (H ⊗d K) g in
  (forall n : nat, (n < (dim H)^2 + (dim K)^2)%N ->
    \Tr (M false \o iter n (fun x => E (M true \o x \o (M true)^A)) rho \o (M false)^A) =
    \Tr (N false \o iter n (fun x => F (N true \o x \o (N true)^A)) sigma \o (N false)^A)) ->
  forall n : nat,
    \Tr (M false \o iter n (fun x => E (M true \o x \o (M true)^A)) rho \o (M false)^A) =
    \Tr (N false \o iter n (fun x => F (N true \o x \o (N true)^A)) sigma \o (N false)^A).
Proof.
move => H K M N E F g wg /= h n;
  exact: (@quantum_loop_observation_finite H K M N E F _ _ h n).
Qed.

(* IndependentRewardLoop *)

Lemma rqpd_loop_independent_statement :
  forall M N body1 body2 loop1 loop2 A B,
  complete_instrument M -> complete_instrument N ->
  loop_realizes loop1 M body1 -> loop_realizes loop2 N body2 ->
  ast loop1 -> ast loop2 -> effect A ->
  valid_rqpd B body1 body2 (independent_loop_pre M N A B) ->
  valid_rqpd (independent_loop_pre M N A B) loop1 loop2 A.
Proof.
move => M N b1 b2 l1 l2 A B cm cn rl1 rl2 al1 al2 ea body.
split;
  first exact: body.2.1.
split;
  first exact: ea.
move => g wg.
pose h := @out M N b1 b2 l1 A B cm cn rl1 al1 body g wg.
have wh : state_wf h := @out_wf M N b1 b2 l1 A B cm cn rl1 al1 body g wg.
have wl := @run_preserves_state_statement l1 _ (marginals_wf_statement wg).1.
have wr := @run_preserves_state_statement l2 _ (marginals_wf_statement wg).2.
have me : raw_mass (run l1 (left g)) = raw_mass (run l2 (right g)).
  rewrite (@al1 _ (marginals_wf_statement wg).1)(@al2 _ (marginals_wf_statement wg).2).
  by rewrite (marginals_mass_statement wg).1 (marginals_mass_statement wg).2.
have [k [ek hk]] := packing_completion wl wr me wh
  (@out_left M N b1 b2 l1 A B cm cn rl1 al1 body g wg)
  (@out_right M N b1 b2 l1 l2 A B cm cn rl1 rl2 al1 body g wg).
exists k;
  split;
  first exact: ek.
have hm : raw_mass k = raw_mass g.
  by rewrite - (marginals_mass_statement ek.2.2.1).1 ek.2.2.2.1 (@al1 _ (marginals_wf_statement wg).1) (marginals_mass_statement wg).1.
rewrite hm addrK.
apply: (le_trans (@out_reward M N b1 b2 l1 A B cm cn rl1 al1 ea body g wg)).
exact: (@reward_mono _ _ A h k (effect_cost ea).2 (fun st => obslf_psd (ea st)) wh.1 ek.2.2.1.1 wh.2.1 ek.2.2.1.2.1 hk).
Qed.

(* IndependentRewardCases *)

Section IndependentRewardCases.

Let H := Hq.
Let HK := Hjoint.
(* Figure 4 uses local pullbacks. Each instrument supplies its own branch
   witnesses by acting on the corresponding side of the input coupling. *)
Lemma rqpd_case_independent_statement :
  forall (O T : finType)
  (selected : O -> T -> bool) (M : O -> semantics.kernel)
  (N : T -> semantics.kernel) (b1 : O -> command) (b2 : T -> command)
  c1 c2 A B,
  complete_instrument M -> complete_instrument N ->
  case_realizes c1 M b1 -> case_realizes c2 N b2 ->
  (forall o, ast (b1 o)) -> (forall t, ast (b2 t)) -> effect B ->
  (forall o t, selected o t -> valid_rqpd (A o t) (b1 o) (b2 t) B) ->
  valid_rqpd (independent_pre selected M N A) c1 c2 B.
Proof.
move => O T selected M N b1 b2 c1 c2 A B cm cn rc1 rc2 ac1 ac2 eb branches.
have ae o t : selected o t -> effect (A o t).
  move => sel;
  exact: (branches o t sel).1.
have ep := @pre_effect O T selected M N A ae cm cn.
split;
  first exact: ep.
split;
  first exact: eb.
move => g wg.
pose middle (ot : O * T) := mid (M ot.1) (N ot.2) wg.
have wm ot : state_wf (middle ot) := mid_wf (M ot.1) (N ot.2) wg.
pose post (ot : O * T) (h : @joint_state) :=
  exact_witness (b1 ot.1) (b2 ot.2) (middle ot) h /\
  (if selected ot.1 ot.2 then reward_expect (A ot.1 ot.2) (middle ot) else 0) <= reward_expect B h.
pose out ot := xget (fun _ : S * S => (0 : 'End(HK))) [set h|post ot h].
have ho ot : post ot (out ot).
  rewrite /out;
  apply: xgetPex;
  case sel : (selected ot.1 ot.2).
- have [h [wh cost]] := (branches ot.1 ot.2 sel).2.2 _ (wm ot).
    exists h;
    rewrite /post sel;
    split;
    first exact: wh.
    have em : raw_mass h = raw_mass (middle ot).
      have ml := (marginals_mass_statement wh.2.2.1).1.
      rewrite wh.2.2.2.1 ((ac1 ot.1) _ (marginals_wf_statement (wm ot)).1) (marginals_mass_statement (wm ot)).1 in ml.
      exact: esym ml.
    by move: cost;
    rewrite em addrK.
- exists (joint_run (b1 ot.1) (b2 ot.2) (middle ot));
    rewrite /post sel;
    split.
  + exact: joint_witness_sub (ac1 ot.1) (ac2 ot.2) (wm ot).
  + exact: reward_positive (effect_cost eb).2 (fun st => obslf_psd (eb st))
        (@joint_run_wf (b1 ot.1) (b2 ot.2) _ (wm ot)).1
        (@joint_run_wf (b1 ot.1) (b2 ot.2) _ (wm ot)).2.1.
    have wo ot := (ho ot).1.2.2.1.
    have el : (fun s => \sum_ot run (b1 ot.1) (left (middle ot)) s) = run c1 (left g).
    rewrite (rc1 _ (marginals_wf_statement wg).1);
      apply/funext => s;
      rewrite pair_bigV/=.
    apply: eq_bigr => o _.
    have h := @run_finite T (b1 o) (fun t => left (middle (o, t))) (fun t => (marginals_wf_statement (wm (o, t))).1).
    have e := @mids_left T (M o) N cn g wg.
    have hs := congr1 (fun f : S -> 'End(H) => f s) h.
    rewrite - hs;
      change (run (b1 o) (fun s => \sum_t left (mid (M o) (N t) wg) s) s = run (b1 o) (apply_kernel (M o) (left g)) s).
    by rewrite e.
    have er : (fun s => \sum_ot run (b2 ot.2) (right (middle ot)) s) = run c2 (right g).
    rewrite (rc2 _ (marginals_wf_statement wg).2);
      apply/funext => s;
      rewrite pair_bigV/= exchange_big.
    apply: eq_bigr => t _.
    have h := @run_finite O (b2 t) (fun o => right (middle (o, t))) (fun o => (marginals_wf_statement (wm (o, t))).2).
    have e := @mids_right O M (N t) cm g wg.
    have hs := congr1 (fun f : S -> 'End(H) => f s) h.
    rewrite - hs;
      change (run (b2 t) (fun s => \sum_o right (mid (M o) (N t) wg) s) s = run (b2 t) (apply_kernel (N t) (right g)) s).
    by rewrite e.
    have wd : state_wf (fun s => \sum_ot run (b1 ot.1) (left (middle ot)) s).
    rewrite el;
      exact: (@run_preserves_state_statement c1 _ (marginals_wf_statement wg).1).
    have we : state_wf (fun s => \sum_ot run (b2 ot.2) (right (middle ot)) s).
    rewrite er;
      exact: (@run_preserves_state_statement c2 _ (marginals_wf_statement wg).2).
    have ec := finite_exact_coupling (fun ot => (ho ot).1) wd we.
    exists (fun st => \sum_ot out ot st);
      split;
      first by rewrite /exact_witness - el - er.
    have em : raw_mass (fun st => \sum_ot out ot st) = raw_mass g.
    rewrite (raw_mass_finite (fun ot => (wo ot).2.1)).
    transitivity (\sum_ot raw_mass (middle ot)).
- apply: eq_bigr => ot _.
    rewrite - (marginals_mass_statement (wo ot)).1 (ho ot).1.2.2.2.1 ((ac1 ot.1) _ (marginals_wf_statement (wm ot)).1).
    exact: (marginals_mass_statement (wm ot)).1.
- rewrite pair_bigV/=;
    exact: (@mids_mass O T M N cm cn g wg).
  rewrite em addrK.
  have erwd : reward_expect B (fun st => \sum_ot out ot st) = \sum_ot reward_expect B (out ot).
  exact: (@reward_finite [the finType of (O * T)%type] [the countType of (S * S)%type] HK B out eb wo).
  rewrite erwd (@pre_pairing O T selected M N A ae g wg) pair_bigV/=.
  apply: ler_sum => o _;
    apply: ler_sum => t _;
    exact: (ho (o, t)).2.
Qed.

Lemma rqpd_case_matched_weak_statement :
  forall (O : finType)
  (M N : O -> semantics.kernel) (b1 b2 : O -> command) c1 c2 A B,
  complete_instrument M -> complete_instrument N ->
  case_realizes c1 M b1 -> case_realizes c2 N b2 ->
  (forall o, ast (b1 o) /\ ast (b2 o) /\ valid_rqpd (A o) (b1 o) (b2 o) B) ->
  valid_rqpd (independent_pre (fun o t => o == t) M N (fun o _ => A o)) c1 c2 B.
Proof.
move => O M N b1 b2 c1 c2 A B cm cn rc1 rc2 branches.
have [oi _] := complete_instrument_inhabited cm.
apply: (@rqpd_case_independent_statement O O (fun o t => o == t) M N b1 b2 c1 c2 (fun o _ => A o) B cm cn rc1 rc2).
- move => o;
    exact: (branches o).1.
- move => o;
    exact: (branches o).2.1.
- exact: (branches oi).2.2.2.1.
- move => o t /eqP <- ;
    exact: (branches o).2.2.
Qed.

End IndependentRewardCases.

Local Lemma effect_from_reward_sum (O : finType) (W : O -> joint_observable)
    (D : O -> joint_state -> joint_state) :
  (forall o, effect (W o)) ->
  (forall g, state_wf g -> (\sum_o raw_mass (D o g)) = raw_mass g) ->
  (forall o g, state_wf g -> reward_expect (W o) g <= raw_mass (D o g)) ->
  effect (fun st => \sum_o W o st).
Proof.
move => effectW total bound st.
pose B := fun uv => \sum_o W o uv.
have psdB uv : B uv \is psdlf.
  rewrite psdlfE; apply: sumv_ge0 => o _.
  exact: psdlf_ge0 (obslf_psd (effectW o uv)).
rewrite obslfE; apply/andP; split; first exact: psdlf_ge0 (psdB st).
apply/lef_trden => rho; rewrite comp_lfun1l.
pose g := cqstate.point st rho.
have wg : state_wf g := vdistr_state_wf g.
have test : reward_expect B g = Re (\Tr (B st \o rho)).
  rewrite /reward_expect (fin_supp_sum (S := [fset st]%fset)).
  - move => u; rewrite in_fset1 => nu.
    by rewrite /g pointE (negbTE nu) comp_lfun0r linear0.
  - by rewrite psum1 /g pointE eqxx.
have comparison : reward_expect B g <= raw_mass g.
  rewrite /reward_expect /B (observable_sum_reward effectW wg) -(total g wg).
  by apply: ler_sum => o _; exact: bound o g wg.
have mass_g := congr1 (fun z : C => Re z) (@raw_native_mass _ _ g).
rewrite /g cqstate.point_mass/= in mass_g.
rewrite test mass_g in comparison.
have p1 := psdlf_TrM (psdB st) (denlf_psd (is_denlf rho)).
have p2 := psdlf_trlf (denlf_psd (is_denlf rho)).
by rewrite - (RRe_real (ger0_real p1)) - (RRe_real (ger0_real p2)) lecR.
Qed.

Local Lemma reward_bounded_by_mass (A : joint_observable) g :
  effect A -> state_wf g -> reward_expect A g <= raw_mass g.
Proof.
move => ea wg.
have ub st : A st ⊑ (1 : R)%:C *: (\1 : 'End(Hjoint)).
  by rewrite rmorph1 scale1r; exact: obslf_le1 (ea st).
have h := @reward_mass_bound [the countType of (S * S)%type] Hjoint A g 1
  (effect_cost ea).2 ub wg.1 wg.2.1.
by move: h; rewrite mul1r.
Qed.

Lemma local_reward_measurement_left_statement :
  forall (O : finType)
    (M : O -> semantics.kernel) (B : O -> joint_observable),
  complete_instrument M -> (forall o, effect (B o)) ->
  let A := fun st => \sum_o kernel_pullback_left (M o) (B o) st in
  effect A /\ reward_measurement_left M A B.
Proof.
move => O M B cm eb /=.
pose D := fun o g => lift_left (M o) g.
pose W := fun o => kernel_pullback_left (M o) (B o).
have ew o : effect (W o) := left_effect (M o) (eb o).
have pairing o g (wg : state_wf g) : reward_expect (W o) g = reward_expect (B o) (D o g).
  exact: (left_pairing (M o) (eb o) wg).
split.
- apply: (@effect_from_reward_sum O W D ew).
  + move => g wg.
    have idle := @instrument_left_idle O M cm g wg.
    have sm := @raw_mass_finite O S Hq (fun o => right (D o g))
      (fun o => (marginals_wf_statement (lift_left_wf (M o) wg)).2.2.1).
    change (raw_mass (fun s => \sum_o right (D o g) s) = \sum_o raw_mass (right (D o g))) in sm.
    rewrite /D idle (marginals_mass_statement wg).2 in sm.
    rewrite sm; apply: eq_bigr => o _.
    exact: (esym (marginals_mass_statement (lift_left_wf (M o) wg)).2).
  + move => o g wg; rewrite (pairing o g wg).
    exact: reward_bounded_by_mass (eb o) (lift_left_wf (M o) wg).
- move => g wg; exists (fun o => D o g).
  split; first by move => o; exact: (conj (lift_left_wf (M o) wg) (lift_left_marginal (M o) wg)).
  split; first exact: (@instrument_left_idle O M cm g wg).
  rewrite /reward_expect (observable_sum_reward ew wg).
  apply: ler_sum => o _; rewrite -/(reward_expect (W o) g) -/(reward_expect (B o) (D o g)).
  by rewrite (pairing o g wg).
Qed.

Lemma local_reward_measurement_right_statement :
  forall (O : finType)
    (M : O -> semantics.kernel) (B : O -> joint_observable),
  complete_instrument M -> (forall o, effect (B o)) ->
  let A := fun st => \sum_o kernel_pullback_right (M o) (B o) st in
  effect A /\ reward_measurement_right M A B.
Proof.
move => O M B cm eb /=.
pose D := fun o g => lift_right (M o) g.
pose W := fun o => kernel_pullback_right (M o) (B o).
have ew o : effect (W o) := right_effect (M o) (eb o).
have pairing o g (wg : state_wf g) : reward_expect (W o) g = reward_expect (B o) (D o g).
  exact: (right_pairing (M o) (eb o) wg).
split.
- apply: (@effect_from_reward_sum O W D ew).
  + move => g wg.
    have idle := @instrument_right_idle O M cm g wg.
    have sm := @raw_mass_finite O S Hq (fun o => left (D o g))
      (fun o => (marginals_wf_statement (lift_right_wf (M o) wg)).1.2.1).
    change (raw_mass (fun s => \sum_o left (D o g) s) = \sum_o raw_mass (left (D o g))) in sm.
    rewrite /D idle (marginals_mass_statement wg).1 in sm.
    rewrite sm; apply: eq_bigr => o _.
    exact: (esym (marginals_mass_statement (lift_right_wf (M o) wg)).1).
  + move => o g wg; rewrite (pairing o g wg).
    exact: reward_bounded_by_mass (eb o) (lift_right_wf (M o) wg).
- move => g wg; exists (fun o => D o g).
  split; first by move => o; exact: (conj (lift_right_wf (M o) wg) (lift_right_marginal (M o) wg)).
  split; first exact: (@instrument_right_idle O M cm g wg).
  rewrite /reward_expect (observable_sum_reward ew wg).
  apply: ler_sum => o _; rewrite -/(reward_expect (W o) g) -/(reward_expect (B o) (D o g)).
  by rewrite (pairing o g wg).
Qed.

Local Lemma register_kraus_row (O : finType) K c :
  @register_kraus O K c -> forall s t,
  (denote c s t : 'SO(Hq)) = if s == t then krausso (K s) else 0.
Proof.
move => d; case: d => [|u q U|u q phi] s t.
- rewrite /= skip_semE.
  rewrite eq_sym; case: (s == t) => //.
  apply/superopP => x; rewrite !soE (big_pred1 tt); first by case.
  by rewrite comp_lfun1l adjf1 comp_lfun1r.
- rewrite /= /unitary_sem /sunit /= /sunit_def.
  rewrite eq_sym; case: (s == t) => //.
  rewrite liftfso_formso; apply/superopP => x.
  by rewrite !soE (big_pred1 tt); first by case.
- rewrite /= /initial_sem /sunit /= /sunit_def.
  rewrite eq_sym; case: (s == t) => //.
  rewrite -(@initialso_onb _ _ _ eb) liftfso_krausso.
  by rewrite liftf_funE.
Qed.

Local Lemma register_kraus_ast (O : finType) K c : @register_kraus O K c -> ast c.
Proof.
case => [|u q U|u q phi].
- exact: skip_ast.
- exact: unitary_ast.
- exact: initialize_ast.
Qed.

Lemma rqpd_register_derivability_statement :
  forall (O T : finType) K L c d A, @register_kraus O K c -> @register_kraus T L d ->
  effect A -> rqpd_derives true_side (register_reward_pullback K L A) c d A.
Proof.
move => O T K L c d A kc ld ea.
have pull : register_reward_pullback K L A = joint_wp c d A.
  apply/funext => [[s t]]; rewrite /register_reward_pullback /joint_wp.
  rewrite (fin_supp_sum (S := [fset (s, t)]%fset)).
  - move => [u v]; rewrite in_fset1 xpair_eqE /= (eq_sym u s) (eq_sym v t).
    rewrite (register_kraus_row kc s u) (register_kraus_row ld t v).
    rewrite -dualso_tens.
    case ls : (s == u); case rs : (t == v) => // _.
    - by rewrite tenso0 dualso0 abort_soE.
    - by rewrite ten0so dualso0 abort_soE.
    - by rewrite ten0so dualso0 abort_soE.
  - rewrite psum1 /= (register_kraus_row kc s s) (register_kraus_row ld t t) !eqxx.
    rewrite -dualso_tens tenso_kraus dualso_krausE pair_bigV.
    by [].
rewrite pull; exact: RD_channel ea (register_kraus_ast kc) (register_kraus_ast ld).
Qed.

(* RewardCoupledLoopRule *)

Lemma rqpd_loop_coupled_statement :
  forall M N b1 b2 l1 l2 A B T,
  complete_instrument M -> complete_instrument N ->
  loop_realizes l1 M b1 -> loop_realizes l2 N b2 -> effect A -> effect T ->
  reward_measurement_property (marginal_side (measurement_agreement M N))
    M N A (fun o => if o then B else T) -> valid_rqpd B b1 b2 A ->
  rqpd_under (marginal_side (loop_measurement_agreement M N b1 b2)) A l1 l2 T.
Proof.
move => M N b1 b2 l1 l2 A B T cm cn rl1 rl2 ea et meas body.
split;
  first exact: ea.
split;
  first exact: et.
move => g wg ga.
pose Good := @rewardCoupledLoopStep_good M N b1 b2.
pose exitf := @rewardCoupledLoopStep_terminated M N A B T.
pose step := @rewardCoupledLoopStep_next M N b1 b2 A B T.
have gwf h : Good h -> state_wf h by move => hh;
  exact: hh.1.
have sg h : Good h -> Good (step h) := @rewardCoupledLoopStep_next_good M N b1 b2 A B T cm cn meas body h.
have ew h : Good h -> state_wf (exitf h) := @rewardCoupledLoopStep_terminated_wf M N b1 b2 A B T cm cn meas h.
have ms h : Good h -> raw_mass (exitf h) + raw_mass (step h) <= raw_mass h :=
  @rewardCoupledLoopStep_exit_next_mass M N b1 b2 A B T cm cn meas body h.
have gg : Good g := conj wg ga.
pose out := @output [the countType of (store * store)%type] Hjoint Good exitf step gwf sg ew ms g gg.
have wo : state_wf out := @output_wf _ _ _ _ _ gwf sg ew ms g gg.
have el : left out = run l1 (left g).
  have he := @output_linear_series _ _ Good exitf step gwf sg ew ms
    {summable store -> 'End(Hq)} (@left_summable store store Hq Hq : {linear _ -> _})
    (@left_summable_contraction store store Hq Hq) g gg.
  have ss := @linear_terms_summable _ _ Good exitf step gwf sg ew ms
    {summable store -> 'End(Hq)} (@left_summable store store Hq Hq : {linear _ -> _})
    (@left_summable_contraction store store Hq Hq) g gg.
  apply/funext => s.
  change (left_summable out s = run l1 (left g) s).
  rewrite he (sum_summableE s (summable_cvg (f := Summable.build ss))).
  rewrite (@rl1 _ (marginals_wf_statement wg).1) /loop_output.
  apply: eq_sum => k.
  change (left (exitf (iter k step g)) s = apply_kernel (M false) (live_state (M true) b1 k (left g)) s).
  by rewrite (@rewardCoupledLoopStep_terminated_iter_marginals M N b1 b2 A B T cm cn meas body k g gg).1.
have er : right out = run l2 (right g).
  have he := @output_linear_series _ _ Good exitf step gwf sg ew ms
    {summable store -> 'End(Hq)} (@right_summable store store Hq Hq : {linear _ -> _})
    (@right_summable_contraction store store Hq Hq) g gg.
  have ss := @linear_terms_summable _ _ Good exitf step gwf sg ew ms
    {summable store -> 'End(Hq)} (@right_summable store store Hq Hq : {linear _ -> _})
    (@right_summable_contraction store store Hq Hq) g gg.
  apply/funext => s.
  change (right_summable out s = run l2 (right g) s).
  rewrite he (sum_summableE s (summable_cvg (f := Summable.build ss))).
  rewrite (@rl2 _ (marginals_wf_statement wg).2) /loop_output.
  apply: eq_sum => k.
  change (right (exitf (iter k step g)) s = apply_kernel (N false) (live_state (N true) b2 k (right g)) s).
  by rewrite (@rewardCoupledLoopStep_terminated_iter_marginals M N b1 b2 A B T cm cn meas body k g gg).2.
have coststep h : Good h ->
  (expect (embed (complement T)) (exitf h) +
  expect (embed (complement A)) (step h) <= expect (embed (complement A)) h)%E :=
  @rewardCoupledLoopStep_complement_step M N b1 b2 A B T cm cn ea et meas body h.
have co := @output_cost _ _ Good exitf step gwf sg ew ms
  (embed (complement A)) (embed (complement T))
  (effect_cost (complement_effect ea)).1 (effect_cost (complement_effect et)).1 coststep g gg.
have cost : reward_expect A g <= reward_expect T out + raw_mass g - raw_mass out.
  rewrite /expect.
rewrite (bounded_expect_statement (effect_cost (complement_effect et)).2 wo)
    (bounded_expect_statement (effect_cost (complement_effect ea)).2 wg) lee_fin in co.
  rewrite (complement_reward et wo) (complement_reward ea wg) in co.
  exact: (proj2 (complement_cost_order _ _ _ _)) co.
exists out;
  split;
  last exact: cost.
split;
  first exact: @run_preserves_state_statement _ _ (marginals_wf_statement wg).1.
split;
  first exact: @run_preserves_state_statement _ _ (marginals_wf_statement wg).2.
split;
  first exact: wo.
exact: conj el er.
Qed.

(* RewardOneSidedLoops *)

Lemma rqpd_loop_left_statement :
  forall M body loop A B T,
  complete_instrument M -> loop_realizes loop M body -> ast loop ->
  effect A -> effect T -> reward_measurement_left M A (fun o => if o then B else T) ->
  valid_rqpd B body Skip A -> valid_rqpd A loop Skip T.
Proof.
move => M b loop A B T cm rl al ea et meas body.
split;
  first exact: ea.
split;
  first exact: et.
move => g wg.
pose Good := @rewardLeftLoopStep_good.
pose exitf := @rewardLeftLoopStep_terminated M A B T.
pose step := @rewardLeftLoopStep_next M b A B T.
have gwf h : Good h -> state_wf h by move => hh;
  exact: hh.
have sg h : Good h -> Good (step h) := @rewardLeftLoopStep_next_good M b A B T meas body h.
have ew h : Good h -> state_wf (exitf h) := @rewardLeftLoopStep_terminated_wf M A B T meas h.
have ms h : Good h -> raw_mass (exitf h) + raw_mass (step h) <= raw_mass h :=
  @rewardLeftLoopStep_exit_next_mass M b A B T meas body h.
have gg : Good g := wg.
pose cuts := @positiveExitLimits_cut [the countType of (store * store)%type] Hjoint exitf step.
pose out := @output [the countType of (store * store)%type] Hjoint Good exitf step gwf sg ew ms g gg.
have wo : state_wf out := @output_wf _ _ _ _ _ gwf sg ew ms g gg.
have activeE : left out = run loop (left g).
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
  by rewrite (@rewardLeftLoopStep_terminated_iter_marginal M b A B T meas body k g gg).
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
    have hpart := @rewardLeftLoopStep_idle_partition M b A B T meas body h hh.
    have he := congr1 (fun f : store -> 'End(Hq) => f s) hpart.
    by rewrite /right in he;
    rewrite he.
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
  have [wlo wro] := marginals_wf_statement wo.
  have [ml mo] := marginals_mass_statement wo;
    have [mg mr] := marginals_mass_statement wg.
  rewrite /left in activeE.
  have em : raw_mass (right out) = raw_mass (right g).
  rewrite mo - ml activeE (@al _ wl) mg - mr;
    reflexivity.
  have ei := state_le_mass_eq wro wr io em.
  have coststep h : Good h ->
  (expect (embed (complement T)) (exitf h) +
  expect (embed (complement A)) (step h) <= expect (embed (complement A)) h)%E :=
  @rewardLeftLoopStep_complement_step M b A B T ea et meas body h.
  have co := @output_cost _ _ Good exitf step gwf sg ew ms
  (embed (complement A)) (embed (complement T))
  (effect_cost (complement_effect ea)).1 (effect_cost (complement_effect et)).1 coststep g gg.
  have cost : reward_expect A g <= reward_expect T out + raw_mass g - raw_mass out.
  rewrite /expect.
  rewrite (bounded_expect_statement (effect_cost (complement_effect et)).2 wo)
    (bounded_expect_statement (effect_cost (complement_effect ea)).2 wg) lee_fin in co.
  rewrite (complement_reward et wo) (complement_reward ea wg) in co.
  exact: (proj2 (complement_cost_order _ _ _ _)) co.
  exists out;
    split;
    last exact: cost.
  split;
    first exact: @run_preserves_state_statement _ _ wl.
  split;
    first exact: @run_preserves_state_statement _ _ wr.
  split;
    first exact: wo.
  split.
- exact: activeE.
- by rewrite (@run_skip _ wr) ei.
Qed.

Lemma rqpd_loop_right_statement :
  forall M body loop A B T,
  complete_instrument M -> loop_realizes loop M body -> ast loop ->
  effect A -> effect T -> reward_measurement_right M A (fun o => if o then B else T) ->
  valid_rqpd B Skip body A -> valid_rqpd A Skip loop T.
Proof.
move => M b loop A B T cm rl al ea et meas body.
split;
  first exact: ea.
split;
  first exact: et.
move => g wg.
pose Good := @rewardRightLoopStep_good.
pose exitf := @rewardRightLoopStep_terminated M A B T.
pose step := @rewardRightLoopStep_next M b A B T.
have gwf h : Good h -> state_wf h by move => hh;
  exact: hh.
have sg h : Good h -> Good (step h) := @rewardRightLoopStep_next_good M b A B T meas body h.
have ew h : Good h -> state_wf (exitf h) := @rewardRightLoopStep_terminated_wf M A B T meas h.
have ms h : Good h -> raw_mass (exitf h) + raw_mass (step h) <= raw_mass h :=
  @rewardRightLoopStep_exit_next_mass M b A B T meas body h.
have gg : Good g := wg.
pose cuts := @positiveExitLimits_cut [the countType of (store * store)%type] Hjoint exitf step.
pose out := @output [the countType of (store * store)%type] Hjoint Good exitf step gwf sg ew ms g gg.
have wo : state_wf out := @output_wf _ _ _ _ _ gwf sg ew ms g gg.
have activeE : right out = run loop (right g).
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
  by rewrite (@rewardRightLoopStep_terminated_iter_marginal M b A B T meas body k g gg).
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
    have hpart := @rewardRightLoopStep_idle_partition M b A B T meas body h hh.
    have he := congr1 (fun f : store -> 'End(Hq) => f s) hpart.
    by rewrite /left in he;
    rewrite he.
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
  have [wlo wro] := marginals_wf_statement wo.
  have [ml mo] := marginals_mass_statement wo;
    have [mg mr] := marginals_mass_statement wg.
  rewrite /right in activeE.
  have em : raw_mass (left out) = raw_mass (left g).
  rewrite ml - mo activeE (@al _ wr) mr - mg;
    reflexivity.
  have ei := state_le_mass_eq wlo wl io em.
  have coststep h : Good h ->
  (expect (embed (complement T)) (exitf h) +
  expect (embed (complement A)) (step h) <= expect (embed (complement A)) h)%E :=
  @rewardRightLoopStep_complement_step M b A B T ea et meas body h.
  have co := @output_cost _ _ Good exitf step gwf sg ew ms
  (embed (complement A)) (embed (complement T))
  (effect_cost (complement_effect ea)).1 (effect_cost (complement_effect et)).1 coststep g gg.
  have cost : reward_expect A g <= reward_expect T out + raw_mass g - raw_mass out.
  rewrite /expect.
  rewrite (bounded_expect_statement (effect_cost (complement_effect et)).2 wo)
    (bounded_expect_statement (effect_cost (complement_effect ea)).2 wg) lee_fin in co.
  rewrite (complement_reward et wo) (complement_reward ea wg) in co.
  exact: (proj2 (complement_cost_order _ _ _ _)) co.
  exists out;
    split;
    last exact: cost.
  split;
    first exact: @run_preserves_state_statement _ _ wl.
  split;
    first exact: @run_preserves_state_statement _ _ wr.
  split;
    first exact: wo.
  split.
- by rewrite (@run_skip _ wl) ei.
- exact: activeE.
Qed.

Lemma rqpd_calculus_soundness_statement :
  forall G A B c1 c2,
  rqpd_derives G A c1 c2 B -> rqpd_under G A c1 c2 B.
Proof.
move => G A B c1 c2 d;
  elim: d => {G A B c1 c2}.
- move => G A ea;
    exact: (rqpd_under_from_valid G (@rqpd_skip_statement A ea)).
- move => A c1 c2 ea ac1 ac2;
    exact: (rqpd_under_from_valid true_side (@rqpd_channel_backward_statement A c1 c2 ea ac1 ac2)).
- move => G A A' B B' c1 c2 ea eb hp hq _ h;
    exact: (@rqpd_consequence_statement G A A' B B' c1 c2 ea eb hp hq h).
- move => G D A B c1 c2 side _ h;
    exact: (@rqpd_weaken_statement G D A B c1 c2 side h).
- move => G D A B T c1 c2 d1 d2 _ h1 _ h2 entails;
    exact: (@rqpd_sequence_side_statement G D A B T c1 c2 d1 d2 h1 h2 entails).
- move => O G w A B c1 c2 pos weights _ branches;
    exact: (@rqpd_convex_pre_statement O G w A B c1 c2 pos weights branches).
- move => O G M N b1 b2 c1 c2 A B T cm cn rc1 rc2 ea et meas _ branches.
  exact: @rqpd_case_coupled_statement O G M N b1 b2 c1 c2 A B T cm cn rc1 rc2 ea et meas (fun o => rqpd_valid_from_under (branches o)).
- move => M N b1 b2 l1 l2 A B T cm cn rl1 rl2 ea et meas _ body.
  exact: @rqpd_loop_coupled_statement M N b1 b2 l1 l2 A B T cm cn rl1 rl2 ea et meas (rqpd_valid_from_under body).
- move => O T sel M N b1 b2 c1 c2 A B cm cn rc1 rc2 ast1 ast2 eb _ branches.
  apply: (rqpd_under_from_valid true_side (@rqpd_case_independent_statement O T sel M N b1 b2 c1 c2 A B cm cn rc1 rc2 ast1 ast2 eb _)).
  by move => o t selected; apply: rqpd_valid_from_under; apply: branches.
- move => M N body1 body2 loop1 loop2 A B cm cn rl1 rl2 ast1 ast2 ea _ body.
  exact: (rqpd_under_from_valid true_side
    (@rqpd_loop_independent_statement M N body1 body2 loop1 loop2 A B cm cn rl1 rl2 ast1 ast2 ea (rqpd_valid_from_under body))).
- move => O M body c d A B T cm rc ea et meas _ branches.
  exact: (rqpd_under_from_valid true_side
    (@rqpd_case_left_statement O M body c d A B T cm rc ea et meas (fun o => rqpd_valid_from_under (branches o)))).
- move => O M body c d A B T cm rc ea et meas _ branches.
  exact: (rqpd_under_from_valid true_side
    (@rqpd_case_right_statement O M body c d A B T cm rc ea et meas (fun o => rqpd_valid_from_under (branches o)))).
- move => M body loop A B T cm rl al ea et meas _ ib.
  exact: (rqpd_under_from_valid true_side
    (@rqpd_loop_left_statement M body loop A B T cm rl al ea et meas (rqpd_valid_from_under ib))).
- move => M body loop A B T cm rl al ea et meas _ ib.
  exact: (rqpd_under_from_valid true_side
    (@rqpd_loop_right_statement M body loop A B T cm rl al ea et meas (rqpd_valid_from_under ib))).
Qed.

Lemma rqpd_kernel_soundness_statement :
  forall H K G A E F B, @rqpd_kernel_derives H K G A E F B ->
  cq_active_reward_valid G E F A B.
Proof.
move => H K G A E F B proof; elim: proof => {H K G A E F B}.
- move => G A B c d dc.
  have [ea [eb valid]] := @rqpd_calculus_soundness_statement G A B c d dc.
  split; first exact: (fun st => conj (ea st) (eb st)).
  exact: valid.
- move => H K V W U G A B E F Efull Ffull Cframe fid _ ih eE eF.
  split.
  + move => st; split.
    * exact: (frame_effect U ((ih.1 st).1) (is_obslf Cframe)).
    * exact: (frame_effect U ((ih.1 st).2) (is_obslf Cframe)).
  + exact: (@cq_separable_frame_statement H K V W U G E F Efull Ffull A B
      Cframe fid (is_obslf Cframe) ih eE eF).
Qed.
