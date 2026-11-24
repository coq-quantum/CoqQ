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
(* # Relational quantum projection logic                                      *)
(*                                                                            *)
(* ## Interfaces                                                              *)
(*                                                                            *)
(*         cq_active_supported == support in a projector on the active        *)
(*                                registers.                                  *)
(*     channel_image_projector == the least support of the joint channel      *)
(*                                image.                                      *)
(*         singleton_projector == a projector restricted to one classical     *)
(*                                block.                                      *)
(* projective_measurement_property                                            *)
(*                             == branch couplings with the specified         *)
(*                                supports.                                   *)
(*          projective_derives == command derivations for projective          *)
(*                                validity.                                   *)
(*   projective_kernel_derives == the kernel extension with separable         *)
(*                                framing.                                    *)
(*                                                                            *)
(* ## Main results                                                            *)
(*                                                                            *)
(* channel_image_exists_statement                                             *)
(*                             == the channel-image projector has the stated  *)
(*                                least support.                              *)
(* channel_image_singleton_statement                                          *)
(*                             == singleton support reduces to the chosen     *)
(*                                kernel blocks.                              *)
(* projective_calculus_soundness_statement                                    *)
(*                             == command derivations preserve the stated     *)
(*                                support.                                    *)
(* projective_kernel_soundness_statement                                      *)
(*                             == the framed kernel calculus preserves        *)
(*                                support.                                    *)
(******************************************************************************)

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Unset SsrOldRewriteGoalsOrder.

Local Open Scope ring_scope.
Local Open Scope lfun_scope.
Local Open Scope classical_set_scope.
Local Close Scope ereal_scope.
Local Notation C := hermitian.C.
Local Notation store := (Countable.clone cmem _).
Local Notation S := (Countable.clone cmem _).

Section SeparableFrame.

Context {H K V W : chsType}.
Local Notation Active := (tensor_space H K).

Definition cq_active_supported (X : (store * store)%type -> 'FP(Active))
    (g : (store * store)%type -> 'End(Active)) : Prop :=
  forall st, X st \o g st \o X st = g st.

Definition cq_active_projective_valid (E : semType store store H H)
    (F : semType store store K K) (X Y : (store * store)%type -> 'FP(Active)) : Prop :=
  forall g, state_wf g -> cq_active_supported X g -> exists out,
    exact_coupling
      (apply_kernel E (@marginal_left store store H K g))
      (apply_kernel F (@marginal_right store store H K g)) out /\
    cq_active_supported Y out.

End SeparableFrame.

Definition image_support_upper c1 c2 (X : projective_assertion)
    (st : store * store) (D : 'FP(Hjoint)) : Prop :=
  forall g, state_wf g -> supported X g ->
    D \o joint_run c1 c2 g st \o D = joint_run c1 c2 g st.

Definition image_support_least c1 c2 X st (D : 'FP(Hjoint)) : Prop :=
  image_support_upper c1 c2 X st D /\
  forall E : 'FP(Hjoint), image_support_upper c1 c2 X st E ->
    (D : 'End(Hjoint)) ⊑ E.

Definition channel_image_projector c1 c2 (X : projective_assertion) : projective_assertion :=
  fun st => xget (\1 : 'FP(Hjoint)) [set D | image_support_least c1 c2 X st D].

(* Restrict the pre-projector to one classical input block. The two entries
   of the program kernels leading to any chosen output block are now just
   finite-matrix operations. Store-preserving channels give SO-P at st. *)
Definition singleton_projector (st : store * store) (X : 'FP(Hjoint))
    : projective_assertion :=
  fun uv => if uv == st then X else (0%:VF : 'FP(Hjoint)).

Definition projective_measurement_property {O : finType}
    (M N : O -> semantics.kernel) X (Y : O -> projective_assertion) : Prop :=
  forall g, state_wf g -> supported X g -> exists out : O -> joint_state,
    (forall o, exact_coupling
      (apply_kernel (M o) (left g)) (apply_kernel (N o) (right g)) (out o) /\
      supported (Y o) (out o)).

Definition projective_measurement_left {O : finType}
    (M : O -> semantics.kernel) X (Y : O -> projective_assertion) : Prop :=
  forall g, state_wf g -> supported X g -> exists out : O -> joint_state,
    (forall o, state_wf (out o) /\
      left (out o) = apply_kernel (M o) (left g) /\ supported (Y o) (out o)) /\
    sum_unary (fun o => right (out o)) = right g.

Definition projective_measurement_right {O : finType}
    (M : O -> semantics.kernel) X (Y : O -> projective_assertion) : Prop :=
  forall g, state_wf g -> supported X g -> exists out : O -> joint_state,
    (forall o, state_wf (out o) /\
      right (out o) = apply_kernel (M o) (right g) /\ supported (Y o) (out o)) /\
    sum_unary (fun o => left (out o)) = left g.

Inductive projective_derives : projective_assertion -> command -> command ->
    projective_assertion -> Prop :=
| PR_skip X : projective_derives X Skip Skip X
| PR_channel X c1 c2 : ast c1 -> ast c2 ->
    projective_derives X c1 c2 (channel_image_projector c1 c2 X)
| PR_sequence X Y Z c1 c2 d1 d2 :
    projective_derives X c1 c2 Y -> projective_derives Y d1 d2 Z ->
    projective_derives X (Sequence c1 d1) (Sequence c2 d2) Z
| PR_consequence X X' Y Y' c1 c2 :
    (forall g, state_wf g -> supported X g -> supported X' g) ->
    (forall g, state_wf g -> supported Y' g -> supported Y g) ->
    projective_derives X' c1 c2 Y' -> projective_derives X c1 c2 Y
| PR_case (O : finType) (M N : O -> semantics.kernel)
    (b1 b2 : O -> command) c1 c2 X Y Z :
    complete_instrument M -> complete_instrument N ->
    case_realizes c1 M b1 -> case_realizes c2 N b2 ->
    projective_measurement_property M N X Y ->
    (forall o, projective_derives (Y o) (b1 o) (b2 o) Z) ->
    projective_derives X c1 c2 Z
| PR_loop M N b1 b2 l1 l2 X Y Z :
    complete_instrument M -> complete_instrument N ->
    loop_realizes l1 M b1 -> loop_realizes l2 N b2 ->
    projective_measurement_property M N X (fun o => if o then Y else Z) ->
    projective_derives Y b1 b2 X -> projective_derives X l1 l2 Z
| PR_case_left (O : finType) (M : O -> semantics.kernel)
    (b : O -> command) c d X Y Z :
    complete_instrument M -> case_realizes c M b ->
    projective_measurement_left M X Y ->
    (forall o, projective_derives (Y o) (b o) d Z) -> projective_derives X c d Z
| PR_case_right (O : finType) (M : O -> semantics.kernel)
    (b : O -> command) c d X Y Z :
    complete_instrument M -> case_realizes d M b ->
    projective_measurement_right M X Y ->
    (forall o, projective_derives (Y o) c (b o) Z) -> projective_derives X c d Z
| PR_loop_left M body loop X Y Z :
    complete_instrument M -> loop_realizes loop M body -> ast loop ->
    projective_measurement_left M X (fun o => if o then Y else Z) ->
    projective_derives Y body Skip X -> projective_derives X loop Skip Z
| PR_loop_right M body loop X Y Z :
    complete_instrument M -> loop_realizes loop M body -> ast loop ->
    projective_measurement_right M X (fun o => if o then Y else Z) ->
    projective_derives Y Skip body X -> projective_derives X Skip loop Z
(* Section 7.1 names Equiv without displaying its premises in the cited
   figures. Here either command may be replaced by one with equal denotation. *)
| PR_equiv X Y c d c' d' :
    (forall s t, denote c s t = denote c' s t) ->
    (forall s t, denote d s t = denote d' s t) ->
    projective_derives X c d Y -> projective_derives X c' d' Y.

(* The frame rule changes the memory spaces and needs a separability
   condition in addition to the pre-projector. Program leaves use precisely
   the ordinary denotations. Framing may be iterated on the resulting kernels. *)
Inductive projective_kernel_derives : forall H K : chsType,
    (((store * store)%type -> 'End(tensor_space H K)) -> Prop) ->
    ((store * store)%type -> 'FP(tensor_space H K)) ->
    semType store store H H -> semType store store K K ->
    ((store * store)%type -> 'FP(tensor_space H K)) -> Prop :=
| PKD_program X Y c d : projective_derives X c d Y ->
    @projective_kernel_derives Hq Hq true_side X (denote c) (denote d) Y
| PKD_frame (H K V W : chsType)
    (U : 'FGI(tensor_space (tensor_space H K) (tensor_space V W),
              tensor_space (tensor_space H V) (tensor_space K W)))
    G X Y E F
    (Efull : semType store store (tensor_space H V) (tensor_space H V))
    (Ffull : semType store store (tensor_space K W) (tensor_space K W))
    (Cframe : 'FP(tensor_space V W)) :
    frame_identification U -> @projective_kernel_derives H K G X E F Y ->
    (forall s t x, Efull s t x = tensor_map (E s t) (\:1 : 'SO(V)) x) ->
    (forall s t x, Ffull s t x = tensor_map (F s t) (\:1 : 'SO(W)) x) ->
    @projective_kernel_derives (tensor_space H V) (tensor_space K W)
      (cq_frame_decomposition U G)
      (fun st => (supph (framed_operator U (X st) Cframe) : 'FP(_))) Efull Ffull
      (fun st => (supph (framed_operator U (Y st) Cframe) : 'FP(_))).

(* ProjectiveLeftLoopStep *)

Section ProjectiveLeftLoopStep.

Variables (M : bool -> kernel)
  (b : command) (X Y Z : @projective_assertion).
Hypotheses (cm : complete_instrument M)
  (meas : projective_measurement_left M X (fun o => if o then Y else Z))
  (body : projective_valid Y b Skip X).
Definition projectiveLeftLoopStep_good (g : @joint_state) := state_wf g /\ supported X g.
Definition projectiveLeftLoopStep_measurementP g (h : bool -> @joint_state) : Prop :=
  (forall o, state_wf (h o) /\ left (h o) = apply_kernel (M o) (left g) /\
  supported (if o then Y else Z) (h o)) /\ sum_unary (fun o => right (h o)) = right g.
Definition projectiveLeftLoopStep_measured g := xget (fun _ _ => (0 : 'End(Hjoint))) [set h | projectiveLeftLoopStep_measurementP g h].
Lemma projectiveLeftLoopStep_measuredP g : projectiveLeftLoopStep_good g -> projectiveLeftLoopStep_measurementP g (projectiveLeftLoopStep_measured g).
Proof.
move => gg;
  rewrite /projectiveLeftLoopStep_measured;
  apply: xgetPex;
  exact: meas g gg.1 gg.2.
Qed.

Definition projectiveLeftLoopStep_nextP g (h : @joint_state) : Prop :=
  exact_witness b Skip (projectiveLeftLoopStep_measured g true) h /\ supported X h.
Definition projectiveLeftLoopStep_next g := xget (fun _ => (0 : 'End(Hjoint))) [set h | projectiveLeftLoopStep_nextP g h].
Lemma projectiveLeftLoopStep_nextP_holds g : projectiveLeftLoopStep_good g -> projectiveLeftLoopStep_nextP g (projectiveLeftLoopStep_next g).
Proof.
move => gg;
  rewrite /projectiveLeftLoopStep_next;
  apply: xgetPex.
exact: body _ ((projectiveLeftLoopStep_measuredP gg).1 true).1 ((projectiveLeftLoopStep_measuredP gg).1 true).2.2.
Qed.

Lemma projectiveLeftLoopStep_next_good g : projectiveLeftLoopStep_good g -> projectiveLeftLoopStep_good (projectiveLeftLoopStep_next g).
Proof.
move => gg;
  exact: conj (projectiveLeftLoopStep_nextP_holds gg).1.2.2.1 (projectiveLeftLoopStep_nextP_holds gg).2.
Qed.

Definition projectiveLeftLoopStep_terminated g := projectiveLeftLoopStep_measured g false.
Lemma projectiveLeftLoopStep_terminated_wf g : projectiveLeftLoopStep_good g -> state_wf (projectiveLeftLoopStep_terminated g).
Proof.
move => gg;
  exact: ((projectiveLeftLoopStep_measuredP gg).1 false).1.
Qed.

Lemma projectiveLeftLoopStep_terminated_supported g : projectiveLeftLoopStep_good g -> supported Z (projectiveLeftLoopStep_terminated g).
Proof.
move => gg;
  exact: ((projectiveLeftLoopStep_measuredP gg).1 false).2.2.
Qed.

Lemma projectiveLeftLoopStep_next_idle g : projectiveLeftLoopStep_good g -> right (projectiveLeftLoopStep_next g) = right (projectiveLeftLoopStep_measured g true).
Proof.
move => gg;
  have hn := (projectiveLeftLoopStep_nextP_holds gg).1.2.2.2.2.
change (right (projectiveLeftLoopStep_next g) = run Skip (right (projectiveLeftLoopStep_measured g true))) in hn.
by rewrite (@run_skip _ (marginals_wf_statement ((projectiveLeftLoopStep_measuredP gg).1 true).1).2) in hn.
Qed.

Lemma projectiveLeftLoopStep_idle_partition g : projectiveLeftLoopStep_good g ->
  (fun s => right (projectiveLeftLoopStep_terminated g) s + right (projectiveLeftLoopStep_next g) s) = right g.
Proof.
move => gg;
  rewrite (projectiveLeftLoopStep_next_idle gg).
have h := (projectiveLeftLoopStep_measuredP gg).2;
  rewrite /sum_unary in h.
have e : (fun s => right (projectiveLeftLoopStep_terminated g) s + right (projectiveLeftLoopStep_measured g true) s) =
  (fun s => \sum_o right (projectiveLeftLoopStep_measured g o) s).
  by apply/funext => s;
  rewrite big_bool addrC.
by rewrite e.
Qed.

Lemma projectiveLeftLoopStep_exit_next_mass g : projectiveLeftLoopStep_good g -> raw_mass (projectiveLeftLoopStep_terminated g) + raw_mass (projectiveLeftLoopStep_next g) <= raw_mass g.
Proof.
move => gg.
have wt := projectiveLeftLoopStep_terminated_wf gg;
  have wn := (projectiveLeftLoopStep_nextP_holds gg).1.2.2.1.
have mt := (@marginals_mass_statement store store Hq Hq _ wt).2.
have mn := (@marginals_mass_statement store store Hq Hq _ wn).2.
have mg := (@marginals_mass_statement store store Hq Hq g gg.1).2.
rewrite - mt - mn - mg.
have rt := (marginals_wf_statement wt).2;
  have rn := (marginals_wf_statement wn).2.
have ma := @raw_mass_add store Hq _ _ rt.2.1 rn.2.1.
rewrite (projectiveLeftLoopStep_idle_partition gg) in ma;
  by rewrite - ma.
Qed.

Lemma projectiveLeftLoopStep_iter_good n g : projectiveLeftLoopStep_good g -> projectiveLeftLoopStep_good (iter n projectiveLeftLoopStep_next g).
Proof.
elim: n => [//|n IH gg];
  exact: projectiveLeftLoopStep_next_good (IH gg).
Qed.

Lemma projectiveLeftLoopStep_next_marginal g : projectiveLeftLoopStep_good g ->
  left (projectiveLeftLoopStep_next g) = run b (apply_kernel (M true) (left g)).
Proof.
move => gg.
have hn := (projectiveLeftLoopStep_nextP_holds gg).1.2.2.2.1.
have hm := ((projectiveLeftLoopStep_measuredP gg).1 true).2.1.
exact (eq_trans hn (congr1 (run b) hm)).
Qed.

Lemma projectiveLeftLoopStep_iter_marginal n g : projectiveLeftLoopStep_good g -> left (iter n projectiveLeftLoopStep_next g) = live_state (M true) b n (left g).
Proof.
move => gg;
  elim: n => [//|n IH].
by rewrite iterS (projectiveLeftLoopStep_next_marginal (projectiveLeftLoopStep_iter_good n gg)) /= IH.
Qed.

Lemma projectiveLeftLoopStep_terminated_iter_marginal n g : projectiveLeftLoopStep_good g ->
  left (projectiveLeftLoopStep_terminated (iter n projectiveLeftLoopStep_next g)) = apply_kernel (M false) (live_state (M true) b n (left g)).
Proof.
move => gg;
  have hm := ((projectiveLeftLoopStep_measuredP (projectiveLeftLoopStep_iter_good n gg)).1 false).2.1.
rewrite /projectiveLeftLoopStep_terminated hm (projectiveLeftLoopStep_iter_marginal n gg);
  reflexivity.
Qed.

End ProjectiveLeftLoopStep.

(* ProjectiveLoopStep *)

Section ProjectiveLoopStep.

Lemma projectiveLoopStep_native_run_mass_le c (d : @unary_state) :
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
  (b1 b2 : command) (X Y Z : @projective_assertion).
Hypotheses (cm : complete_instrument M)
  (meas : projective_measurement_property M N X (fun o => if o then Y else Z))
  (body : projective_valid Y b1 b2 X).
Definition projectiveLoopStep_good (g : @joint_state) := state_wf g /\ supported X g.
Definition projectiveLoopStep_measurementP g (h : bool -> @joint_state) : Prop :=
  forall o, exact_coupling (apply_kernel (M o) (left g))
  (apply_kernel (N o) (right g)) (h o) /\ supported (if o then Y else Z) (h o).
Definition projectiveLoopStep_measured g := xget (fun _ _ => (0 : 'End(Hjoint))) [set h | projectiveLoopStep_measurementP g h].
Lemma projectiveLoopStep_measuredP g : projectiveLoopStep_good g -> projectiveLoopStep_measurementP g (projectiveLoopStep_measured g).
Proof.
move => gg;
  rewrite /projectiveLoopStep_measured;
  apply: xgetPex;
  exact: meas g gg.1 gg.2.
Qed.

Definition projectiveLoopStep_nextP g (h : @joint_state) : Prop :=
  exact_witness b1 b2 (projectiveLoopStep_measured g true) h /\ supported X h.
Definition projectiveLoopStep_next g := xget (fun _ => (0 : 'End(Hjoint))) [set h | projectiveLoopStep_nextP g h].
Lemma projectiveLoopStep_nextP_holds g : projectiveLoopStep_good g -> projectiveLoopStep_nextP g (projectiveLoopStep_next g).
Proof.
move => gg;
  rewrite /projectiveLoopStep_next;
  apply: xgetPex.
exact: body _ (projectiveLoopStep_measuredP gg true).1.2.2.1 (projectiveLoopStep_measuredP gg true).2.
Qed.

Lemma projectiveLoopStep_next_good g : projectiveLoopStep_good g -> projectiveLoopStep_good (projectiveLoopStep_next g).
Proof.
move => gg;
  exact: conj (projectiveLoopStep_nextP_holds gg).1.2.2.1 (projectiveLoopStep_nextP_holds gg).2.
Qed.

Definition projectiveLoopStep_terminated g := projectiveLoopStep_measured g false.
Lemma projectiveLoopStep_terminated_wf g : projectiveLoopStep_good g -> state_wf (projectiveLoopStep_terminated g).
Proof.
move => gg;
  exact: (projectiveLoopStep_measuredP gg false).1.2.2.1.
Qed.

Lemma projectiveLoopStep_terminated_supported g : projectiveLoopStep_good g -> supported Z (projectiveLoopStep_terminated g).
Proof.
move => gg;
  exact: (projectiveLoopStep_measuredP gg false).2.
Qed.

Lemma projectiveLoopStep_measured_mass g : projectiveLoopStep_good g ->
  raw_mass (projectiveLoopStep_measured g true) + raw_mass (projectiveLoopStep_measured g false) = raw_mass g.
Proof.
move => gg;
  have wl := (marginals_wf_statement gg.1).1.
have hs o := (@apply_kernel_wf (M o) _ wl).2.1.
have h := @cm _ wl.
change (raw_mass (sum_unary (fun o => apply_kernel (M o) (left g))) = raw_mass (left g)) in h.
rewrite /sum_unary (raw_mass_finite hs) big_bool in h.
have em o : raw_mass (apply_kernel (M o) (left g)) = raw_mass (projectiveLoopStep_measured g o).
  have hm := (@marginals_mass_statement store store Hq Hq _ (projectiveLoopStep_measuredP gg o).1.2.2.1).1.
  by rewrite (projectiveLoopStep_measuredP gg o).1.2.2.2.1 in hm.
by rewrite (em true) (em false) (@marginals_mass_statement store store Hq Hq g gg.1).1 in h.
Qed.

Lemma projectiveLoopStep_next_mass_le g : projectiveLoopStep_good g -> raw_mass (projectiveLoopStep_next g) <= raw_mass (projectiveLoopStep_measured g true).
Proof.
move => gg;
  have hn := projectiveLoopStep_nextP_holds gg.
have em := (@marginals_mass_statement store store Hq Hq (projectiveLoopStep_next g) hn.1.2.2.1).1.
rewrite - em hn.1.2.2.2.1.
have le := @projectiveLoopStep_native_run_mass_le b1 _ (marginals_wf_statement (projectiveLoopStep_measuredP gg true).1.2.2.1).1.
have mt := (@marginals_mass_statement store store Hq Hq _ (projectiveLoopStep_measuredP gg true).1.2.2.1).1.
by rewrite mt in le.
Qed.

Lemma projectiveLoopStep_exit_next_mass g : projectiveLoopStep_good g -> raw_mass (projectiveLoopStep_terminated g) + raw_mass (projectiveLoopStep_next g) <= raw_mass g.
Proof.
move => gg;
  apply: (le_trans (lerD (lexx _) (projectiveLoopStep_next_mass_le gg))).
by rewrite /projectiveLoopStep_terminated addrC (projectiveLoopStep_measured_mass gg).
Qed.

Lemma projectiveLoopStep_next_marginals g : projectiveLoopStep_good g ->
  left (projectiveLoopStep_next g) = run b1 (apply_kernel (M true) (left g)) /\
  right (projectiveLoopStep_next g) = run b2 (apply_kernel (N true) (right g)).
Proof.
move => gg;
  have hn := projectiveLoopStep_nextP_holds gg;
  have hm := projectiveLoopStep_measuredP gg true.
split;
  [rewrite /left hn.1.2.2.2.1 /left hm.1.2.2.2.1|rewrite /right hn.1.2.2.2.2 /right hm.1.2.2.2.2];
  reflexivity.
Qed.

Lemma projectiveLoopStep_iter_good n g : projectiveLoopStep_good g -> projectiveLoopStep_good (iter n projectiveLoopStep_next g).
Proof.
elim: n => [//|n IH gg];
  exact: projectiveLoopStep_next_good (IH gg).
Qed.

Lemma projectiveLoopStep_iter_marginals n g : projectiveLoopStep_good g ->
  left (iter n projectiveLoopStep_next g) = live_state (M true) b1 n (left g) /\
  right (iter n projectiveLoopStep_next g) = live_state (N true) b2 n (right g).
Proof.
move => gg;
  elim: n => [//|n [il ir]].
by rewrite iterS (projectiveLoopStep_next_marginals (projectiveLoopStep_iter_good n gg)).1 (projectiveLoopStep_next_marginals (projectiveLoopStep_iter_good n gg)).2 /= il ir.
Qed.

Lemma projectiveLoopStep_terminated_iter_marginals n g : projectiveLoopStep_good g ->
  left (projectiveLoopStep_terminated (iter n projectiveLoopStep_next g)) = apply_kernel (M false) (live_state (M true) b1 n (left g)) /\
  right (projectiveLoopStep_terminated (iter n projectiveLoopStep_next g)) = apply_kernel (N false) (live_state (N true) b2 n (right g)).
Proof.
move => gg;
  have hm := projectiveLoopStep_measuredP (projectiveLoopStep_iter_good n gg) false.
have [il ir] := projectiveLoopStep_iter_marginals n gg.
split.
- by rewrite /projectiveLoopStep_terminated /left hm.1.2.2.2.1;
    rewrite - il.
- by rewrite /projectiveLoopStep_terminated /right hm.1.2.2.2.2;
    rewrite - ir.
Qed.

End ProjectiveLoopStep.

(* ProjectiveRightLoopStep *)

Section ProjectiveRightLoopStep.

Variables (M : bool -> kernel)
  (b : command) (X Y Z : @projective_assertion).
Hypotheses (cm : complete_instrument M)
  (meas : projective_measurement_right M X (fun o => if o then Y else Z))
  (body : projective_valid Y Skip b X).
Definition projectiveRightLoopStep_good (g : @joint_state) := state_wf g /\ supported X g.
Definition projectiveRightLoopStep_measurementP g (h : bool -> @joint_state) : Prop :=
  (forall o, state_wf (h o) /\ right (h o) = apply_kernel (M o) (right g) /\
  supported (if o then Y else Z) (h o)) /\ sum_unary (fun o => left (h o)) = left g.
Definition projectiveRightLoopStep_measured g := xget (fun _ _ => (0 : 'End(Hjoint))) [set h | projectiveRightLoopStep_measurementP g h].
Lemma projectiveRightLoopStep_measuredP g : projectiveRightLoopStep_good g -> projectiveRightLoopStep_measurementP g (projectiveRightLoopStep_measured g).
Proof.
move => gg;
  rewrite /projectiveRightLoopStep_measured;
  apply: xgetPex;
  exact: meas g gg.1 gg.2.
Qed.

Definition projectiveRightLoopStep_nextP g (h : @joint_state) : Prop :=
  exact_witness Skip b (projectiveRightLoopStep_measured g true) h /\ supported X h.
Definition projectiveRightLoopStep_next g := xget (fun _ => (0 : 'End(Hjoint))) [set h | projectiveRightLoopStep_nextP g h].
Lemma projectiveRightLoopStep_nextP_holds g : projectiveRightLoopStep_good g -> projectiveRightLoopStep_nextP g (projectiveRightLoopStep_next g).
Proof.
move => gg;
  rewrite /projectiveRightLoopStep_next;
  apply: xgetPex.
exact: body _ ((projectiveRightLoopStep_measuredP gg).1 true).1 ((projectiveRightLoopStep_measuredP gg).1 true).2.2.
Qed.

Lemma projectiveRightLoopStep_next_good g : projectiveRightLoopStep_good g -> projectiveRightLoopStep_good (projectiveRightLoopStep_next g).
Proof.
move => gg;
  exact: conj (projectiveRightLoopStep_nextP_holds gg).1.2.2.1 (projectiveRightLoopStep_nextP_holds gg).2.
Qed.

Definition projectiveRightLoopStep_terminated g := projectiveRightLoopStep_measured g false.
Lemma projectiveRightLoopStep_terminated_wf g : projectiveRightLoopStep_good g -> state_wf (projectiveRightLoopStep_terminated g).
Proof.
move => gg;
  exact: ((projectiveRightLoopStep_measuredP gg).1 false).1.
Qed.

Lemma projectiveRightLoopStep_terminated_supported g : projectiveRightLoopStep_good g -> supported Z (projectiveRightLoopStep_terminated g).
Proof.
move => gg;
  exact: ((projectiveRightLoopStep_measuredP gg).1 false).2.2.
Qed.

Lemma projectiveRightLoopStep_next_idle g : projectiveRightLoopStep_good g -> left (projectiveRightLoopStep_next g) = left (projectiveRightLoopStep_measured g true).
Proof.
move => gg;
  have hn := (projectiveRightLoopStep_nextP_holds gg).1.2.2.2.1.
change (left (projectiveRightLoopStep_next g) = run Skip (left (projectiveRightLoopStep_measured g true))) in hn.
by rewrite (@run_skip _ (marginals_wf_statement ((projectiveRightLoopStep_measuredP gg).1 true).1).1) in hn.
Qed.

Lemma projectiveRightLoopStep_idle_partition g : projectiveRightLoopStep_good g ->
  (fun s => left (projectiveRightLoopStep_terminated g) s + left (projectiveRightLoopStep_next g) s) = left g.
Proof.
move => gg;
  rewrite (projectiveRightLoopStep_next_idle gg).
have h := (projectiveRightLoopStep_measuredP gg).2;
  rewrite /sum_unary in h.
have e : (fun s => left (projectiveRightLoopStep_terminated g) s + left (projectiveRightLoopStep_measured g true) s) =
  (fun s => \sum_o left (projectiveRightLoopStep_measured g o) s).
  by apply/funext => s;
  rewrite big_bool addrC.
by rewrite e.
Qed.

Lemma projectiveRightLoopStep_exit_next_mass g : projectiveRightLoopStep_good g -> raw_mass (projectiveRightLoopStep_terminated g) + raw_mass (projectiveRightLoopStep_next g) <= raw_mass g.
Proof.
move => gg.
have wt := projectiveRightLoopStep_terminated_wf gg;
  have wn := (projectiveRightLoopStep_nextP_holds gg).1.2.2.1.
have mt := (@marginals_mass_statement store store Hq Hq _ wt).1.
have mn := (@marginals_mass_statement store store Hq Hq _ wn).1.
have mg := (@marginals_mass_statement store store Hq Hq g gg.1).1.
rewrite - mt - mn - mg.
have rt := (marginals_wf_statement wt).1;
  have rn := (marginals_wf_statement wn).1.
have ma := @raw_mass_add store Hq _ _ rt.2.1 rn.2.1.
rewrite (projectiveRightLoopStep_idle_partition gg) in ma;
  by rewrite - ma.
Qed.

Lemma projectiveRightLoopStep_iter_good n g : projectiveRightLoopStep_good g -> projectiveRightLoopStep_good (iter n projectiveRightLoopStep_next g).
Proof.
elim: n => [//|n IH gg];
  exact: projectiveRightLoopStep_next_good (IH gg).
Qed.

Lemma projectiveRightLoopStep_next_marginal g : projectiveRightLoopStep_good g ->
  right (projectiveRightLoopStep_next g) = run b (apply_kernel (M true) (right g)).
Proof.
move => gg.
have hn := (projectiveRightLoopStep_nextP_holds gg).1.2.2.2.2.
have hm := ((projectiveRightLoopStep_measuredP gg).1 true).2.1.
exact (eq_trans hn (congr1 (run b) hm)).
Qed.

Lemma projectiveRightLoopStep_iter_marginal n g : projectiveRightLoopStep_good g -> right (iter n projectiveRightLoopStep_next g) = live_state (M true) b n (right g).
Proof.
move => gg;
  elim: n => [//|n IH].
by rewrite iterS (projectiveRightLoopStep_next_marginal (projectiveRightLoopStep_iter_good n gg)) /= IH.
Qed.

Lemma projectiveRightLoopStep_terminated_iter_marginal n g : projectiveRightLoopStep_good g ->
  right (projectiveRightLoopStep_terminated (iter n projectiveRightLoopStep_next g)) = apply_kernel (M false) (live_state (M true) b n (right g)).
Proof.
move => gg;
  have hm := ((projectiveRightLoopStep_measuredP (projectiveRightLoopStep_iter_good n gg)).1 false).2.1.
rewrite /projectiveRightLoopStep_terminated hm (projectiveRightLoopStep_iter_marginal n gg);
  reflexivity.
Qed.

End ProjectiveRightLoopStep.

(* ProjectiveCases *)

Lemma projective_case_statement :
  forall (O : finType)
  (M N : O -> semantics.kernel) (b1 b2 : O -> command) c1 c2 X Y Z,
  complete_instrument M -> complete_instrument N ->
  case_realizes c1 M b1 -> case_realizes c2 N b2 ->
  projective_measurement_property M N X Y ->
  (forall o, projective_valid (Y o) (b1 o) (b2 o) Z) -> projective_valid X c1 c2 Z.
Proof.
move => O M N b1 b2 c1 c2 X Y Z cm cn rc1 rc2 meas branches.
move => g wg sx.
have [mid hm] := meas g wg sx.
pose post o (h : @joint_state) := exact_witness (b1 o) (b2 o) (mid o) h /\ supported Z h.
pose out o := xget (fun _ : store * store => (0 : 'End(Hjoint))) [set h | post o h].
have ho o : post o (out o).
  rewrite /out;
  apply: xgetPex;
  exact: (branches o) _ (hm o).1.2.2.1 (hm o).2.
exists (fun st => \sum_o out o st);
  split.
- have wl := @run_preserves_state_statement c1 _ (marginals_wf_statement wg).1.
  have wr := @run_preserves_state_statement c2 _ (marginals_wf_statement wg).2.
  rewrite (rc1 _ (marginals_wf_statement wg).1) in wl.
  rewrite (rc2 _ (marginals_wf_statement wg).2) in wr.
  have ec o : exact_coupling
    (run (b1 o) (apply_kernel (M o) (left g)))
    (run (b2 o) (apply_kernel (N o) (right g))) (out o).
    have he := (ho o).1.
    by rewrite - (hm o).1.2.2.2.1 - (hm o).1.2.2.2.2.
  have hf := finite_exact_coupling ec wl wr.
  have hl := rc1 _ (marginals_wf_statement wg).1.
  have hr := rc2 _ (marginals_wf_statement wg).2.
  rewrite /sum_unary in hl hr.
  by rewrite - hl - hr in hf.
- exact: supported_finite (fun o => (ho o).2).
Qed.

Lemma projective_case_left_statement :
  forall (O : finType)
  (M : O -> semantics.kernel) (b : O -> command) c d X Y Z,
  complete_instrument M -> case_realizes c M b ->
  projective_measurement_left M X Y ->
  (forall o, projective_valid (Y o) (b o) d Z) -> projective_valid X c d Z.
Proof.
move => O M b c d X Y Z cm rc meas branches.
have [oi _] := complete_instrument_inhabited cm.
move => g wg sx.
have [mid [hm total]] := meas g wg sx.
pose post o (h : @joint_state) := exact_witness (b o) d (mid o) h /\ supported Z h.
pose out o := xget (fun _ : store * store => (0 : 'End(Hjoint))) [set h | post o h].
have ho o : post o (out o).
  rewrite /out;
  apply: xgetPex;
  exact: (branches o) _ (hm o).1 (hm o).2.2.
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
  have ec o : exact_coupling
    (run (b o) (apply_kernel (M o) (left g)))
    (run d (right (mid o))) (out o).
    have he := (ho o).1.
    by rewrite - (hm o).2.1.
  have hf := finite_exact_coupling ec wl wr.
  have hl := rc _ (marginals_wf_statement wg).1;
    rewrite /sum_unary in hl.
  by rewrite - hl er in hf.
- exact: supported_finite (fun o => (ho o).2).
Qed.

Lemma projective_case_right_statement :
  forall (O : finType)
  (M : O -> semantics.kernel) (b : O -> command) c d X Y Z,
  complete_instrument M -> case_realizes d M b ->
  projective_measurement_right M X Y ->
  (forall o, projective_valid (Y o) c (b o) Z) -> projective_valid X c d Z.
Proof.
move => O M b c d X Y Z cm rc meas branches.
have [oi _] := complete_instrument_inhabited cm.
move => g wg sx.
have [mid [hm total]] := meas g wg sx.
pose post o (h : @joint_state) := exact_witness c (b o) (mid o) h /\ supported Z h.
pose out o := xget (fun _ : store * store => (0 : 'End(Hjoint))) [set h | post o h].
have ho o : post o (out o).
  rewrite /out;
  apply: xgetPex;
  exact: (branches o) _ (hm o).1 (hm o).2.2.
have er : (fun s => \sum_o run c (left (mid o)) s) = run c (left g).
  have h := @run_finite O c (fun o => left (mid o)) (fun o => (marginals_wf_statement (hm o).1).1).
  change (run c (sum_unary (fun o => left (mid o))) = (fun s => \sum_o run c (left (mid o)) s)) in h.
  by rewrite total in h;
  symmetry.
exists (fun st => \sum_o out o st);
  split.
- have wl := @run_preserves_state_statement c _ (marginals_wf_statement wg).1.
  have wr := @run_preserves_state_statement d _ (marginals_wf_statement wg).2.
  rewrite - er in wl.
  rewrite (rc _ (marginals_wf_statement wg).2) in wr.
  have ec o : exact_coupling
    (run c (left (mid o)))
    (run (b o) (apply_kernel (M o) (right g))) (out o).
    have he := (ho o).1.
    by rewrite - (hm o).2.1.
  have hf := finite_exact_coupling ec wl wr.
  have hr := rc _ (marginals_wf_statement wg).2;
    rewrite /sum_unary in hr.
  by rewrite er - hr in hf.
- exact: supported_finite (fun o => (ho o).2).
Qed.

(* SequenceRules *)

Lemma projective_sequence_statement :
  forall X Y Z c1 c2 d1 d2,
  projective_valid X c1 c2 Y -> projective_valid Y d1 d2 Z ->
  projective_valid X (Sequence c1 d1) (Sequence c2 d2) Z.
Proof.
move => X Y Z c1 c2 d1 d2 v w.
move => g wg sg;
  have [mid [em sm]] := v g wg sg.
have [out [eo so]] := w mid em.2.2.1 sm.
exists out;
  split;
  last exact: so.
exact: (compose_witness wg em eo).
Qed.

Lemma projective_consequence_statement :
  forall X X' Y Y' c1 c2,
  (forall g, state_wf g -> supported X g -> supported X' g) ->
  (forall g, state_wf g -> supported Y' g -> supported Y g) ->
  projective_valid X' c1 c2 Y' -> projective_valid X c1 c2 Y.
Proof.
move => X X' Y Y' c1 c2 pre post v.
move => g wg sg;
  have [out [ew supp]] := v g wg (pre g wg sg).
exists out;
  split;
  first exact: ew.
exact: post out ew.2.2.1 supp.
Qed.

(* StructuralRulesProofs *)

Lemma projective_skip_statement :
  forall X, projective_valid X Skip Skip X.
Proof.
move => X g wg support;
  exists g;
  split => //;
  exact: skip_witness wg.
Qed.

(* CountableProjectiveFrame *)

Section CountableProjectiveFrame.

Context {H K V W : chsType}.
Let Active := @default_tchsType H K.
Let Frame := @default_tchsType V W.
Let Full := @default_tchsType (@default_tchsType H V) (@default_tchsType K W).
Lemma cq_projective_frame_statement :
  forall
  (U : 'FGI((tensor_space (tensor_space H K) (tensor_space V W)),(tensor_space (tensor_space H V) (tensor_space K W))))
  (E : semType store store H H) (F : semType store store K K)
  (Efull : semType store store (tensor_space H V) (tensor_space H V))
  (Ffull : semType store store (tensor_space K W) (tensor_space K W))
  (X Y : (store * store)%type -> 'FP((tensor_space H K))) (Cframe : 'FP((tensor_space V W))),
  frame_identification U -> cq_active_projective_valid E F X Y ->
  (forall s t x, Efull s t x = tensor_map (E s t) (\:1 : 'SO(V)) x) ->
  (forall s t x, Ffull s t x = tensor_map (F s t) (\:1 : 'SO(W)) x) ->
  forall (O : countType) (a : O -> (store * store)%type -> 'End((tensor_space H K)))
    (b : O -> 'End((tensor_space V W))) (g : (store * store)%type -> 'End((tensor_space (tensor_space H V) (tensor_space K W)))),
  state_wf g ->
  (forall o, state_wf (a o) /\ cq_active_supported X (a o) /\
    b o \is denlf /\ Cframe \o b o \o Cframe = b o) ->
  summable (fun o => mass (a o) * Re (\Tr (b o))) ->
  sum (fun o => mass (a o) * Re (\Tr (b o))) <= 1 ->
  (forall st, g st = sum (fun o => framed_operator U (a o st) (b o))) ->
  exists out, exact_coupling
    (apply_kernel Efull
      (@marginal_left store store (H ⊗d V) (K ⊗d W) g))
    (apply_kernel Ffull
      (@marginal_right store store (H ⊗d V) (K ⊗d W) g)) out /\
    forall st,
      framed_operator U (Y st : 'End((tensor_space H K))) (Cframe : 'End((tensor_space V W))) \o out st \o
      framed_operator U (Y st : 'End((tensor_space H K))) (Cframe : 'End((tensor_space V W))) = out st.
Proof.
move => U E F Efull Ffull X Y Cframe fid av eE eF O a b g wg dab sm mb eg.
pose wa := fun o => (dab o).1.
pose db := fun o => (dab o).2.2.1.
have [r pr] := choice (fun (o : O) => av (a o)(wa o)(dab o).2.1).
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
- move => st.
  pose ri := fun (o : O)(st : S * S) => frame U (r o st)(b o).
  have wri o : state_wf (ri o) := frame_wf U (wr o)(db o).
  have sri : summable (fun o => Summable.build(wri o).2.1).
    exact (@frameSeries_packed_summable O [the countType of(S * S)%type] H K V W U r b wr db sr).
  have ps : summable (fun o => ri o st).
    exact (@point_summable O [the countType of(S * S)%type] Full ri (fun o => (wri o).2.1) sri st).
  change (frame U (Y st) Cframe \o z st \o frame U (Y st)Cframe = z st).
  rewrite /z resultE.
  change (frame U (Y st)Cframe \o sum (fun o => ri o st) \o frame U (Y st)Cframe = sum (fun o => ri o st)).
  rewrite (tensor_support.sandwich_sum _ ps);
    apply: eq_sum => o.
  by rewrite /ri !frame_comp (pr o).2 (dab o).2.2.2.
Qed.

End CountableProjectiveFrame.

(* ChannelImage *)

Lemma channel_image_exists_statement :
  forall X c1 c2 st,
  exists D : 'FP(Hjoint), image_support_least c1 c2 X st D.
Proof.
move => X c1 c2 st.
pose P : set (@joint_state) :=
  fun g => state_wf g /\ supported X g.
pose D : {hspace Hjoint} :=
  (\cups_(g in P) supph (joint_run c1 c2 g st))%HS.
exists (D : 'FP(Hjoint));
  split.
- move => g wg sg;
    apply/(proj2 (@compressed_support Hjoint (joint_run c1 c2 g st) _ (psdlf_herm ((@joint_run_wf c1 c2 g wg).1 st)))).
  change ((supph (joint_run c1 c2 g st) `<=` HSType (D : 'FP(Hjoint)))%HS).
  have hd : HSType (D : 'FP(Hjoint)) = D.
    by apply/hspaceP => x;
    rewrite hsE.
  rewrite hd.
  exact: cups_sup (conj wg sg).
- move => E upper.
  have h : (D `<=` HSType E)%HS.
    apply: cups_glb => g [wg sg].
    apply/(proj1 (@compressed_support Hjoint (joint_run c1 c2 g st) E (psdlf_herm ((@joint_run_wf c1 c2 g wg).1 st)))).
    exact: upper g wg sg.
  by move: h;
    rewrite leh_lef hsE.
Qed.

Lemma projective_channel_statement :
  forall X c1 c2,
  ast c1 -> ast c2 -> projective_valid X c1 c2 (channel_image_projector c1 c2 X).
Proof.
move => X c1 c2 ac1 ac2;
move => g wg sx;
  exists (joint_run c1 c2 g);
  split.
- have [nl nr] := @marginals_wf_statement _ _ Hq Hq g wg.
  split;
    first exact: @run_preserves_state_statement c1 _ nl.
  split;
    first exact: @run_preserves_state_statement c2 _ nr.
  split;
    first exact: @joint_run_wf c1 c2 g wg.
  split;
    first exact: @product_run_left c1 c2 g wg ac2.
  exact: @product_run_right c1 c2 g wg ac1.
- move => st;
    rewrite /channel_image_projector.
  case: xgetP;
    first by move => D _ [upper least];
    exact: upper g wg sx.
  move => none;
    exfalso;
    have [D h] := channel_image_exists_statement X c1 c2 st.
  exact: none D h.
Qed.

Lemma projective_channel_left_statement :
  forall X c,
  ast c ->
  projective_valid X c Skip (channel_image_projector c Skip X).
Proof.
move => X c ac;
  exact: projective_channel_statement X c Skip ac (@skip_ast).
Qed.

Lemma projective_channel_right_statement :
  forall X c,
  ast c ->
  projective_valid X Skip c (channel_image_projector Skip c X).
Proof.
move => X c ac;
  exact: projective_channel_statement X Skip c (@skip_ast) ac.
Qed.

Local Lemma channel_scale (H : chsType) (E : 'SO(H)) (a : C) (rho : 'End(H)) :
  E (a *: rho) = a *: E rho.
Proof. by rewrite linearZ. Qed.

Local Lemma sandwich_scale (H : chsType) (P X : 'End(H)) (a : C) :
  P \o (a *: X) \o P = a *: (P \o X \o P).
Proof. by rewrite -comp_lfunZr -comp_lfunZl. Qed.

Lemma channel_image_singleton_statement :
  forall c d (st uv : store * store) (X : 'FP(Hjoint)),
  channel_image_projector c d (singleton_projector st X) uv =
    (supph (tensor_map (denote c st.1 uv.1) (denote d st.2 uv.2) X)
      : 'FP(Hjoint)).
Proof.
move => c d st uv X.
pose D0 := tensor_map (denote c st.1 uv.1) (denote d st.2 uv.2).
pose D := (supph (D0 X) : 'FP(Hjoint)).
have psX : (X : 'End(Hjoint)) \is psdlf := is_psdlf X.
have psDX : D0 X \is psdlf.
  rewrite psdlfE; exact: tensor_map_positive_statement (psdlf_ge0 psX).
have upper : image_support_upper c d (singleton_projector st X) uv D.
  move => g wg sg.
  have gpoint : g = point_state st (g st).
    apply/funext => s; rewrite /point_state; case: eqP => [ -> // | neq].
    have h := sg s; rewrite /singleton_projector in h.
    have ns : (s == st) = false by apply/eqP.
    by move: h; rewrite ns comp_lfun0l comp_lfun0r => <- .
  have im : joint_run c d g uv = D0 (g st) by rewrite {1}gpoint joint_run_point_raw.
  rewrite /image_support_upper in sg *.
  rewrite im.
  have b : g st ⊑ (\1 : 'End(Hjoint)).
    exact: obslf_le1 (denlf_obs (component_density (state_of_wf wg) st)).
  have x_g : g st ⊑ X.
    have gx := sg st; rewrite /singleton_projector eqxx in gx.
    rewrite -subv_ge0.
    have h : X \o (\1 - g st) \o X = (X : 'End(Hjoint)) - g st.
      by rewrite comp_lfunDr comp_lfunNr comp_lfunDl comp_lfunNl comp_lfun1r projf_idem gx.
    rewrite -h -{2}(hermf_adjE X).
    by apply: gef0_formfV; rewrite subv_ge0.
  have minp : D0 (g st) ⊑ D0 X.
    rewrite -subv_ge0 -linearB.
    apply: tensor_map_positive_statement.
    by rewrite subv_ge0.
  have ps : D0 (g st) \is psdlf.
    rewrite psdlfE; exact: tensor_map_positive_statement (psdlf_ge0 (wg.1 st)).
  apply/(proj2 (@compressed_support _ (D0 (g st)) D (psdlf_herm ps))).
  change (supph (D0 (g st)) `<=` HSType D)%HS.
  have -> : HSType D = supph (D0 X).
    by apply/hspaceP => v; rewrite hsE.
  have h := @supph_lef Hjoint (PsdLf_Build ps) (D0 X) minp.
  by rewrite - (PsdLf_BuildE ps) in h.
have least : image_support_least c d (singleton_projector st X) uv D.
  split; first exact: upper.
  move => E eupper.
  have supported_image : E \o D0 X \o E = D0 X.
    pose predicate (rho : 'End(Hjoint)) := X \o rho \o X = rho -> E \o D0 rho \o E = D0 rho.
    have linearP0 : @NnegZProp C [the lmodType C of 'End(Hjoint)] predicate.
      move => a a0 rho ih supp.
      case az : (a == 0); first by rewrite (eqP az) scale0r linear0 comp_lfun0r comp_lfun0l.
      have eq_s : a *: (X \o rho \o X) = a *: rho :=
        eq_trans (esym (@sandwich_scale Hjoint X rho a)) supp.
      have sx : X \o rho \o X = rho :=
        @scalerI C [the lmodType C of 'End(Hjoint)] a (negbT az) _ _ eq_s.
      have map_a := @channel_scale Hjoint D0 a rho.
      have out_a := congr1 (fun x : 'End(Hjoint) => E \o x \o E) map_a.
      have scaled := congr1 (fun x : 'End(Hjoint) => a *: x) (ih sx).
      exact (eq_trans out_a (eq_trans (@sandwich_scale Hjoint E (D0 rho) a)
        (eq_trans scaled (esym map_a)))).
    have on_den rho : rho \is denlf -> predicate rho.
      move => den supp.
      pose p := cqstate.point st (DenLf_Build den).
      have hp : (p : S * S -> 'End(Hjoint)) = point_state st rho by apply/funext => s; rewrite pointE /point_state.
      have sp : supported (singleton_projector st X) p.
        move => s; rewrite hp /point_state /singleton_projector.
        case: eqP => [_ | _]; first exact: supp.
        by rewrite ?comp_lfun0r ?comp_lfun0l.
      have eq := eupper p (vdistr_state_wf p) sp.
      by rewrite hp joint_run_point_raw in eq.
    have xproj : X \o X \o X = (X : 'End(Hjoint)) by rewrite !projf_idem.
    exact: ((proj1 (@denlf_psdlf_eq_nnegz Hjoint predicate linearP0)) on_den X psX xproj).
  have h := (proj1 (@compressed_support _ (D0 X) E (psdlf_herm psDX))) supported_image.
  have hd : HSType D = supph (D0 X) by apply/hspaceP => v; rewrite hsE.
  by move: h; rewrite -hd leh_lef !hsE.
have p := @xgetPex _ (\1 : 'FP(Hjoint))
  [set E | image_support_least c d (singleton_projector st X) uv E]
  (ex_intro _ D least).
change (image_support_least c d (singleton_projector st X) uv
  (channel_image_projector c d (singleton_projector st X) uv)) in p.
apply/val_inj/le_anti/andP; split.
- exact: p.2 D upper.
- exact: least.2 _ p.1.
Qed.

(* ProjectiveLoopRules *)

Lemma projective_loop_statement :
  forall M N b1 b2 l1 l2 X Y Z,
  complete_instrument M -> complete_instrument N ->
  loop_realizes l1 M b1 -> loop_realizes l2 N b2 ->
  projective_measurement_property M N X (fun o => if o then Y else Z) ->
  projective_valid Y b1 b2 X -> projective_valid X l1 l2 Z.
Proof.
move => M N b1 b2 l1 l2 X Y Z cm cn rl1 rl2 meas body.
move => g wg sx.
pose Good := @projectiveLoopStep_good X.
pose exitf := @projectiveLoopStep_terminated M N Y Z.
pose step := @projectiveLoopStep_next M N b1 b2 X Y Z.
have gwf h : Good h -> state_wf h by move => hh;
  exact: hh.1.
have sg h : Good h -> Good (step h) := @projectiveLoopStep_next_good M N b1 b2 X Y Z meas body h.
have ew h : Good h -> state_wf (exitf h) := @projectiveLoopStep_terminated_wf M N X Y Z meas h.
have ms h : Good h -> raw_mass (exitf h) + raw_mass (step h) <= raw_mass h :=
  @projectiveLoopStep_exit_next_mass M N b1 b2 X Y Z cm meas body h.
have gg : Good g := conj wg sx.
pose out := @output [the countType of (store * store)%type] Hjoint Good exitf step gwf sg ew ms g gg.
have wo : state_wf out := @output_wf _ _ _ _ _ gwf sg ew ms g gg.
have zs h : Good h -> supported Z (exitf h) := @projectiveLoopStep_terminated_supported M N X Y Z meas h.
have sout : supported Z out := @output_supported _ _ _ _ _ gwf sg ew ms Z zs g gg.
pose ts k := @term [the countType of (store * store)%type] Hjoint Good exitf step sg ew g gg k.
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
  by rewrite (@projectiveLoopStep_terminated_iter_marginals M N b1 b2 X Y Z meas body k g gg).1.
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
  by rewrite (@projectiveLoopStep_terminated_iter_marginals M N b1 b2 X Y Z meas body k g gg).2.
exists out;
  split;
  last exact: sout.
split;
  first exact: @run_preserves_state_statement _ _ (marginals_wf_statement wg).1.
split;
  first exact: @run_preserves_state_statement _ _ (marginals_wf_statement wg).2.
split;
  first exact: wo.
exact: conj el er.
Qed.

(* ProjectiveOneSidedLoops *)

Lemma projective_loop_left_statement :
  forall M body loop X Y Z,
  complete_instrument M -> loop_realizes loop M body -> ast loop ->
  projective_measurement_left M X (fun o => if o then Y else Z) ->
  projective_valid Y body Skip X -> projective_valid X loop Skip Z.
Proof.
move => M b loop X Y Z cm rl al meas body.
move => g wg sx.
pose Good := @projectiveLeftLoopStep_good X.
pose exitf := @projectiveLeftLoopStep_terminated M Y Z.
pose step := @projectiveLeftLoopStep_next M b X Y Z.
have gwf h : Good h -> state_wf h by move => hh;
  exact: hh.1.
have sg h : Good h -> Good (step h) := @projectiveLeftLoopStep_next_good M b X Y Z meas body h.
have ew h : Good h -> state_wf (exitf h) := @projectiveLeftLoopStep_terminated_wf M X Y Z meas h.
have ms h : Good h -> raw_mass (exitf h) + raw_mass (step h) <= raw_mass h :=
  @projectiveLeftLoopStep_exit_next_mass M b X Y Z meas body h.
have gg : Good g := conj wg sx.
pose cuts := @positiveExitLimits_cut [the countType of (store * store)%type] Hjoint exitf step.
pose out := @output [the countType of (store * store)%type] Hjoint Good exitf step gwf sg ew ms g gg.
have wo : state_wf out := @output_wf _ _ _ _ _ gwf sg ew ms g gg.
have zs h : Good h -> supported Z (exitf h) := @projectiveLeftLoopStep_terminated_supported M X Y Z meas h.
have sout : supported Z out := @output_supported _ _ _ _ _ gwf sg ew ms Z zs g gg.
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
  by rewrite (@projectiveLeftLoopStep_terminated_iter_marginal M b X Y Z meas body k g gg).
have ci n h : Good h -> state_le (right (cuts n h)) (right h).
  elim: n h => [h hh s|n IH h hh s].
- have [zl zr] := @marginals_zero store store Hq Hq.
    change (marginal_right (fun _ : store * store => (0 : 'End(Hjoint))) s ⊑ right h s).
    rewrite zr - psdlfE;
    exact: (marginals_wf_statement hh.1).2.1.
- have wc := @positiveExitLimits_cut_wf _ _ Good exitf step gwf sg ew ms n (step h) (sg h hh).
    have [ml mr] := @marginals_add store store Hq Hq (exitf h) (cuts n (step h)) (ew h hh).2.1 wc.2.1.
    change (marginal_right (fun st => exitf h st + cuts n (step h) st) s ⊑ right h s).
    rewrite mr.
    apply: (le_trans (levD (lexx _) (IH _ (sg h hh) s))).
    have hpart := @projectiveLeftLoopStep_idle_partition M b X Y Z meas body h hh.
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
  rewrite /left in ea.
  have em : raw_mass (right out) = raw_mass (right g).
  rewrite mo - ml ea (@al _ wl) mg - mr;
    reflexivity.
  have ei := state_le_mass_eq wro wr io em.
  exists out;
    split;
    last exact: sout.
  split;
    first exact: @run_preserves_state_statement _ _ wl.
  split;
    first exact: @run_preserves_state_statement _ _ wr.
  split;
    first exact: wo.
  split.
- exact: ea.
- by rewrite (@run_skip _ wr) ei.
Qed.

Lemma projective_loop_right_statement :
  forall M body loop X Y Z,
  complete_instrument M -> loop_realizes loop M body -> ast loop ->
  projective_measurement_right M X (fun o => if o then Y else Z) ->
  projective_valid Y Skip body X -> projective_valid X Skip loop Z.
Proof.
move => M b loop X Y Z cm rl al meas body.
move => g wg sx.
pose Good := @projectiveRightLoopStep_good X.
pose exitf := @projectiveRightLoopStep_terminated M Y Z.
pose step := @projectiveRightLoopStep_next M b X Y Z.
have gwf h : Good h -> state_wf h by move => hh;
  exact: hh.1.
have sg h : Good h -> Good (step h) := @projectiveRightLoopStep_next_good M b X Y Z meas body h.
have ew h : Good h -> state_wf (exitf h) := @projectiveRightLoopStep_terminated_wf M X Y Z meas h.
have ms h : Good h -> raw_mass (exitf h) + raw_mass (step h) <= raw_mass h :=
  @projectiveRightLoopStep_exit_next_mass M b X Y Z meas body h.
have gg : Good g := conj wg sx.
pose cuts := @positiveExitLimits_cut [the countType of (store * store)%type] Hjoint exitf step.
pose out := @output [the countType of (store * store)%type] Hjoint Good exitf step gwf sg ew ms g gg.
have wo : state_wf out := @output_wf _ _ _ _ _ gwf sg ew ms g gg.
have zs h : Good h -> supported Z (exitf h) := @projectiveRightLoopStep_terminated_supported M X Y Z meas h.
have sout : supported Z out := @output_supported _ _ _ _ _ gwf sg ew ms Z zs g gg.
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
  by rewrite (@projectiveRightLoopStep_terminated_iter_marginal M b X Y Z meas body k g gg).
have ci n h : Good h -> state_le (left (cuts n h)) (left h).
  elim: n h => [h hh s|n IH h hh s].
- have [zl zr] := @marginals_zero store store Hq Hq.
    change (marginal_left (fun _ : store * store => (0 : 'End(Hjoint))) s ⊑ left h s).
    rewrite zl - psdlfE;
    exact: (marginals_wf_statement hh.1).1.1.
- have wc := @positiveExitLimits_cut_wf _ _ Good exitf step gwf sg ew ms n (step h) (sg h hh).
    have [ml mr] := @marginals_add store store Hq Hq (exitf h) (cuts n (step h)) (ew h hh).2.1 wc.2.1.
    change (marginal_left (fun st => exitf h st + cuts n (step h) st) s ⊑ left h s).
    rewrite ml.
    apply: (le_trans (levD (lexx _) (IH _ (sg h hh) s))).
    have hpart := @projectiveRightLoopStep_idle_partition M b X Y Z meas body h hh.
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
  rewrite /right in ea.
  have em : raw_mass (left out) = raw_mass (left g).
  rewrite ml - mo ea (@al _ wr) mr - mg;
    reflexivity.
  have ei := state_le_mass_eq wlo wl io em.
  exists out;
    split;
    last exact: sout.
  split;
    first exact: @run_preserves_state_statement _ _ wl.
  split;
    first exact: @run_preserves_state_statement _ _ wr.
  split;
    first exact: wo.
  split.
- by rewrite (@run_skip _ wl) ei.
- exact: ea.
Qed.

Lemma projective_calculus_soundness_statement :
  forall X Y c1 c2,
  projective_derives X c1 c2 Y -> projective_valid X c1 c2 Y.
Proof.
move => X Y c1 c2 d;
  elim: d => {X Y c1 c2}.
- exact: projective_skip_statement.
- move => X c1 c2 ac1 ac2;
    exact: (@projective_channel_statement X c1 c2 ac1 ac2).
- move => X Y Z c1 c2 d1 d2 _ h1 _ h2;
    exact: (@projective_sequence_statement X Y Z c1 c2 d1 d2 h1 h2).
- move => X X' Y Y' c1 c2 hp hq _ h;
    exact: (@projective_consequence_statement X X' Y Y' c1 c2 hp hq h).
- move => O M N b1 b2 c1 c2 X Y Z cm cn rc1 rc2 meas _ branches.
  exact: (@projective_case_statement O M N b1 b2 c1 c2 X Y Z cm cn rc1 rc2 meas branches).
- move => M N b1 b2 l1 l2 X Y Z cm cn rl1 rl2 meas _ body.
  exact: (@projective_loop_statement M N b1 b2 l1 l2 X Y Z cm cn rl1 rl2 meas body).
- move => O M b c d X Y Z cm rc meas _ branches.
  exact: (@projective_case_left_statement O M b c d X Y Z cm rc meas branches).
- move => O M b c d X Y Z cm rc meas _ branches.
  exact: (@projective_case_right_statement O M b c d X Y Z cm rc meas branches).
- move => M b l X Y Z cm rl al meas _ ih.
  exact: (@projective_loop_left_statement M b l X Y Z cm rl al meas ih).
- move => M b l X Y Z cm rl al meas _ ih.
  exact: (@projective_loop_right_statement M b l X Y Z cm rl al meas ih).
- move => X Y c d c' d' cl dr _ ih g wg gx.
  have [out [ew gy]] := ih g wg gx.
  exists out; split; last exact: gy.
  have eqc h : run c h = run c' h.
    apply/funext => s; rewrite /run /run_kernel.
    by apply: eq_sum => t; rewrite cl.
  have eqd h : run d h = run d' h.
    apply/funext => s; rewrite /run /run_kernel.
    by apply: eq_sum => t; rewrite dr.
  by rewrite /exact_witness -eqc -eqd.
Qed.

Section FramedProjectiveSupport.

Context {H K V W : chsType}.
Local Notation A := (tensor_space H K).
Local Notation B := (tensor_space V W).
Local Notation G := (tensor_space A B).
Local Notation F := (tensor_space (tensor_space H V) (tensor_space K W)).
Variable U : 'FGI(G, F).

Local Lemma framed_projection (X : 'FP(A)) (C0 : 'FP(B)) :
  framed_operator U X C0 \is projlf.
Proof.
apply/projlfP; split.
- by rewrite /framed_operator !(adjf_comp, adjfK) tenf_adj !hermf_adjE -comp_lfunA.
- by rewrite -/(frame U _ _) frame_comp !projf_idem.
Qed.

Local Lemma framed_projection_support (X : 'FP(A)) (C0 : 'FP(B)) :
  (supph (framed_operator U X C0) : 'End(F)) = framed_operator U X C0.
Proof. exact: (supph_Pid (ProjLf_Build (framed_projection X C0))). Qed.

Local Lemma framed_tensor_support (X : 'FP(A)) (C0 : 'FP(B))
    (a : 'End(A)) (b : 'End(B)) :
  framed_operator U X C0 \o framed_operator U a b \o framed_operator U X C0 =
  framed_operator U a b ->
  tensor_op (X \o a \o X) (C0 \o b \o C0) = tensor_op a b.
Proof.
change (frame U X C0 \o frame U a b \o frame U X C0 = frame U a b ->
    tensor_op (X \o a \o X) (C0 \o b \o C0) = tensor_op a b).
rewrite !frame_comp /frame /framed_operator => h.
pose Ui : 'FI(G, F) := U.
have e := congr1 (fun q : 'End(F) => Ui^A \o q \o Ui) h.
by rewrite !tensor_support.isometric_conjugate_cancel in e.
Qed.

Local Lemma projection_sandwich_id (H0 : chsType) (P : 'FP(H0)) (x : 'End(H0)) :
  P \o (P \o x \o P) \o P = P \o x \o P.
Proof.
have q1 : P \o (P \o x) = P \o x by rewrite comp_lfunA projf_idem.
have q2 : (P \o x \o P) \o P = P \o x \o P.
  by rewrite - (comp_lfunA (P \o x) P P) projf_idem.
by rewrite (comp_lfunA P (P \o x) P) q1 q2.
Qed.

Local Lemma framed_supported_left (X : 'FP(A)) (C0 : 'FP(B))
    (a : 'End(A)) (b : 'End(B)) :
  framed_operator U X C0 \o framed_operator U a b \o framed_operator U X C0 =
  framed_operator U a b ->
  b != 0 -> X \o a \o X = a.
Proof.
move => /framed_tensor_support e nb.
pose D := tensor_op X (\1 : 'End(B)).
have h := congr1 (fun q : 'End(G) => D \o q \o D) e.
change (D \o tensor_op (X \o a \o X) (C0 \o b \o C0) \o D =
  D \o tensor_op a b \o D) in h.
rewrite /D !tenf_comp !comp_lfun1l !comp_lfun1r projection_sandwich_id in h.
have tf : tensor_op (X \o a \o X) b = tensor_op a b by rewrite -h e.
have : tensor_op (X \o a \o X - a) b = 0 by rewrite tenfBl tf subrr.
by move/eqP; rewrite tenf_eq0 (negbTE nb) orbF => /eqP/subr0_eq.
Qed.

Local Lemma framed_supported_right (X : 'FP(A)) (C0 : 'FP(B))
    (a : 'End(A)) (b : 'End(B)) :
  framed_operator U X C0 \o framed_operator U a b \o framed_operator U X C0 =
  framed_operator U a b ->
  a != 0 -> C0 \o b \o C0 = b.
Proof.
move => /framed_tensor_support e na.
pose D := tensor_op (\1 : 'End(A)) C0.
have h := congr1 (fun q : 'End(G) => D \o q \o D) e.
change (D \o tensor_op (X \o a \o X) (C0 \o b \o C0) \o D =
  D \o tensor_op a b \o D) in h.
rewrite /D !tenf_comp !comp_lfun1l !comp_lfun1r projection_sandwich_id in h.
have tf : tensor_op a (C0 \o b \o C0) = tensor_op a b by rewrite -h e.
have : tensor_op a (C0 \o b \o C0 - b) = 0 by rewrite tenfBr tf subrr.
by move/eqP; rewrite tenf_eq0 (negbTE na) orFb => /eqP/subr0_eq.
Qed.

End FramedProjectiveSupport.

Lemma projective_kernel_soundness_statement :
  forall H K G X E F Y, @projective_kernel_derives H K G X E F Y ->
  forall g, state_wf g -> G g -> cq_active_supported X g -> exists out,
    exact_coupling
      (apply_kernel E (@marginal_left store store H K g))
      (apply_kernel F (@marginal_right store store H K g)) out /\
    cq_active_supported Y out.
Proof.
move => H K G0 X E F0 Y proof; elim: proof => {H K G0 X E F0 Y}.
- move => X Y c d dc g wg _ sg.
  exact: (@projective_calculus_soundness_statement X Y c d dc g wg sg).
- move => H K V W U G0 X Y E F0 Efull Ffull Cframe fid _ ih eE eF g wg decomposition support.
  have [O [a [b [components [sm [budget sum_g]]]]]] := decomposition.
  pose a0 o := if b o == 0 then (fun _ => 0 : 'End(tensor_space H K)) else a o.
  pose b0 o := if raw_mass (a o) == 0 then (0 : 'End(tensor_space V W)) else b o.
  have za o : raw_mass (a o) == 0 -> a o = fun _ => 0.
    move => /eqP eq; exact: raw_mass0 (components o).1 eq.
  have eqblock o st : framed_operator U (a0 o st) (b0 o) = framed_operator U (a o st) (b o).
    rewrite /a0 /b0; case z : (raw_mass (a o) == 0).
    - rewrite (za o z); case: ifP => _; by rewrite /framed_operator !ten0f !comp_lfun0r ?comp_lfun0l.
    - case: eqP => // -> .
      by rewrite /framed_operator !tenf0 !comp_lfun0r ?comp_lfun0l.
  have eqweight o :
    raw_mass (a0 o) * Re (\Tr (b0 o)) = raw_mass (a o) * Re (\Tr (b o)).
    rewrite /a0 /b0; case z : (raw_mass (a o) == 0); case bz : (b o == 0).
    - by rewrite (eqP bz) !linear0 ?raddf0 !mulr0.
    - by rewrite (eqP z) linear0 ?raddf0 mulr0 mul0r.
    - by rewrite (eqP bz) linear0 ?raddf0 !mulr0.
    - by [].
  have sm0 : summable (fun o => raw_mass (a0 o) * Re (\Tr (b0 o))).
    have eq : (fun o => raw_mass (a0 o) * Re (\Tr (b0 o))) =
        (fun o => raw_mass (a o) * Re (\Tr (b o))).
      by apply/funext => o; exact: eqweight.
    by rewrite eq.
  have budget0 : sum (fun o => raw_mass (a0 o) * Re (\Tr (b0 o))) <= 1.
    by rewrite (eq_sum eqweight).
  have def0 st : g st = sum (fun o => framed_operator U (a0 o st) (b0 o)).
    by rewrite (eq_sum (fun o => eqblock o st)); exact: sum_g.
  have well_a o : state_wf (a0 o).
    rewrite /a0; case z : (b o == 0).
    - exact: vdistr_state_wf (@bottom [the countType of (S * S)%type] (tensor_space H K)).
    - exact: (components o).1.
  have well_b o : b0 o \is denlf.
    rewrite /b0; case: ifP => _.
    - exact: denlf0.
    - exact: (components o).2.1.
  pose P st := ProjLf_Build (@framed_projection H K V W U (X st) Cframe).
  have supp_summand o st :
      P st \o framed_operator U (a o st) (b o) \o P st =
        framed_operator U (a o st) (b o).
    pose terms := fun j => framed_operator U (a j st) (b j).
    have pos j : terms j \is psdlf :=
      frame_positive U ((components j).1.1 st) (denlf_psd (components j).2.1).
    have wj j : state_wf (fun uv => framed_operator U (a j uv) (b j)) :=
      frame_wf U (components j).1 (components j).2.1.
    have all_s : summable (fun j => Summable.build (wj j).2.1) :=
       @frameSeries_packed_summable O [the countType of (S * S)%type] H K V W U
         a b (fun j => (components j).1) (fun j => (components j).2.1) sm.
    have sg : summable terms :=
      @point_summable O [the countType of (S * S)%type] _
        (fun j uv => framed_operator U (a j uv) (b j)) (fun j => (wj j).2.1) all_s st.
    have order : terms o ⊑ g st.
      rewrite sum_g; exact: raw_positive_le_sum (fun j => psdlf_ge0 (pos j)) sg o.
    have pop : (supph (g st) `<=` HSType (P st))%HS.
      apply/(proj1 (@compressed_support _ (g st) (P st) (psdlf_herm (wg.1 st)))).
      by have ss := support st; rewrite /cq_active_supported (framed_projection_support U) in ss.
    apply/(proj2 (@compressed_support _ (terms o) (P st) (psdlf_herm (pos o)))).
    have so := @supph_lef _ (PsdLf_Build (pos o)) (g st) order.
    rewrite - (PsdLf_BuildE (pos o)) in so.
    exact: (le_trans so pop).
  have sup_a o : cq_active_supported X (a0 o).
    move => st; rewrite /a0; case z : (b o == 0); first by rewrite ?comp_lfun0r ?comp_lfun0l.
    exact: (framed_supported_left (supp_summand o st) (negbT z)).
  have sup_b o : Cframe \o b0 o \o Cframe = b0 o.
    rewrite /b0; case z : (raw_mass (a o) == 0); first by rewrite ?comp_lfun0r ?comp_lfun0l.
    have [st nst] : exists st, a o st != 0.
      case: (pselect (exists st, a o st != 0)) => // none; exfalso.
      have ea : a o = fun _ => 0.
        apply/funext => st; apply/eqP/negPn/negP => ns.
        by apply: none; exists st.
      have zero : raw_mass (a o) = 0.
        rewrite ea /raw_mass; under eq_sum do rewrite linear0.
        by rewrite summable_sum_cst0 raddf0.
      by move: z; rewrite zero eqxx.
    exact: (framed_supported_right (supp_summand o st) nst).
  pose good h := exists z,
    exact_coupling (apply_kernel E (@marginal_left S S H K h))
      (apply_kernel F0 (@marginal_right S S H K h)) z /\ cq_active_supported Y z.
  have paired o : good (a0 o).
    rewrite /a0; case: eqP => [zero_b | nonzero].
    - exists (fun _ => 0); split; last by move => st; rewrite /cq_active_supported comp_lfun0r comp_lfun0l.
      have [zl zr] := @marginals_zero S S H K.
      rewrite zl zr !apply_kernel_zero.
      have z : state_wf (fun _ : (S*S)%type => (0 : 'End(tensor_space H K))).
        exact: vdistr_state_wf (@bottom [the countType of (S*S)%type] (tensor_space H K)).
      have [wl wr] := @marginals_wf_statement S S H K _ z.
      rewrite zl zr in wl wr.
      exact: (conj wl (conj wr (conj z (conj zl zr)))).
    - have ba : b o != 0 by apply/eqP.
      have ax := sup_a o; rewrite /a0 (negbTE ba) in ax.
      exact: (ih (a o) (components o).1 (components o).2.2 ax).
  have [r witnesses] := choice paired.
  pose e o := (witnesses o).1.
  pose w o := (e o).2.2.1.
  pose d0 := @result O [the countType of (S * S)%type] H K V W U a0 b0 well_a well_b sm0.
  have g_eq : g = d0 by apply/funext => st; rewrite def0 /d0 resultE.
  pose sr := @out_weight_summable O S H K V W E F0 a0 r b0 well_a well_b e sm0.
  pose z := @result O [the countType of (S * S)%type] H K V W U r b0 w well_b sr.
  exists z; split.
  + rewrite g_eq; exact: (@full_exact O S H K V W U fid E F0 Efull Ffull
      eE eF a0 r b0 well_a well_b e sm0 budget0).
  + move => st; rewrite (framed_projection_support U) /z resultE.
    pose product o uv := framed_operator U (r o uv) (b0 o).
    have zw o : state_wf (product o) := frame_wf U (w o) (well_b o).
    have sumw := @frameSeries_packed_summable O [the countType of (S * S)%type] H K V W
      U r b0 w well_b sr.
    have ps : summable (fun o => product o st) :=
      @point_summable O [the countType of (S * S)%type] _ product (fun o => (zw o).2.1) sumw st.
    rewrite (tensor_support.sandwich_sum _ ps); apply: eq_sum => o.
    by rewrite /product -!/(frame U _ _) !frame_comp ((witnesses o).2 st) (sup_b o).
Qed.
