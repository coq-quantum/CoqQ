(**md**************************************************************************)
(* # Classical-quantum couplings and optimal transport                        *)
(*                                                                            *)
(* Countable classical indices and finite-dimensional quantum factors support *)
(* exact and partial couplings with admissible extended costs.                *)
(*                                                                            *)
(* ## Interfaces                                                              *)
(*                                                                            *)
(*   tensor_space, tensor_op == parsing aliases for CoqQ's native tensor      *)
(*                              product space and operator tensor.            *)
(* marginal_left, marginal_right                                              *)
(*                           == summable partial traces of a joint CQ family. *)
(*            exact_coupling == a joint state with the specified marginals.   *)
(*          partial_coupling == submarginal constraints and a mass-defect     *)
(*                              budget, retaining subnormalization.          *)
(* transport, partial_transport                                               *)
(*                           == infimum of expected cost over the             *)
(*                              corresponding feasible joint states.          *)
(*       transport_feasible == bounded Hermitian dual potentials dominated   *)
(*                              by the transport cost.                        *)
(* partial_transport_feasible == nonpositive bounded potentials with a       *)
(*                              nonnegative mass-defect multiplier.          *)
(*                                                                            *)
(* ## Main results                                                            *)
(*                                                                            *)
(* product_coupling_statement == equal-mass well-formed marginals have the    *)
(*                              stated scaled-product coupling.               *)
(* partial_exists_statement == well-formed marginals admit a budget-one     *)
(*                              partial coupling.                             *)
(* exact_couplings_compact_statement, partial_couplings_compact_statement     *)
(*                           == feasible sets for well-formed marginals are  *)
(*                              compact in trace-l1 space.                    *)
(* transport_attained_statement == admissible exact costs attain their       *)
(*                              infimum for equal-mass well-formed marginals. *)
(* partial_transport_attained_statement == admissible partial costs attain   *)
(*                              their infimum at budget one.                  *)
(* exact_transport_duality_statement == strong duality for admissible costs  *)
(*                              and normalized marginals.                     *)
(* partial_transport_duality_statement == strong duality for admissible      *)
(*                              costs and well-formed marginals at budget one.*)
(******************************************************************************)
From HB Require Import structures.
From mathcomp Require Import all_ssreflect all_algebra sesquilinear field_tactic ring_tactic.
From mathcomp.finmap Require Import finmap.
From quantum.external Require Import complex.
From mathcomp.classical Require Import boolp classical_sets functions cardinality fsbigop.
From mathcomp.reals Require Import reals.
From mathcomp.analysis Require Import ereal topology normedtype sequences convex derive esum.
From quantum Require Import mcextra mcaextra notation mxpred extnum ctopology
  svd mxnorm hermitian inhabited prodvect tensor tensor2 lfpred purification
  superop quantum hspace summable qreg qmem.
From quantum.example.relational Require Import cqstate tensor_support.
From quantum.example.relational Require Import assertion.

Import ArrowAsProduct cqstate hermitian tensor2 superop DefaultQMem.Exports Order.TTheory
  numFieldNormedType.Exports.
Import Order.LTheory GRing.Theory Num.Def Num.Theory.
Import Summable.Exports VDistr.Exports ExtNumTopology quantum.HermitianTopology complex.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Unset SsrOldRewriteGoalsOrder.

Local Open Scope ring_scope.
Local Open Scope complex_scope.
Local Open Scope lfun_scope.
Local Notation R := hermitian.R.
Local Notation C := hermitian.C.

(* Reuse CoqQ's canonical tensor product and its operator/channel APIs.
   These parsing aliases select the default product space without creating
   a second tensor implementation.  ptracef2 discards the right factor;
   ptracef1 discards the left factor.  Both executions retain independent
   quantum factors, including when H and K are the same space. *)
Notation tensor_space := (@default_tchsType) (only parsing).
Notation tensor_op :=
  (@tensor2.tenf _ _ _ _ (@default_tchsType _ _) (@default_tchsType _ _))
  (only parsing).
Notation trace_right :=
  (@tensor2.ptracef2 _ _ _ (@default_tchsType _ _) (@default_tchsType _ _))
  (only parsing).
Notation trace_left :=
  (@tensor2.ptracef1 _ _ _ (@default_tchsType _ _) (@default_tchsType _ _))
  (only parsing).
(* Tensor action is used only on actual linear superoperators, including
   the copied denotation kernels and their Heisenberg duals. *)
Notation tensor_map :=
  (@superop.tenso _ _ _ _ (@default_tchsType _ _) (@default_tchsType _ _))
  (only parsing).
Notation swap_vector :=
  (@tensor2.swapf _ _ (@default_tchsType _ _) (@default_tchsType _ _))
  (only parsing).
Notation swap_operator := (superop.formso swap_vector) (only parsing).

(* One raw CQ-state interface is shared with extended expectations. *)
Notation mass := raw_mass (only parsing).
Notation state_wf := state_wf (only parsing).

Definition normalized {I : countType} {H : chsType} (d : I -> 'End(H)) : Prop :=
  state_wf d /\ mass d = 1.
Definition state_le {I : Type} {H : chsType} (d e : I -> 'End(H)) : Prop :=
  forall i, d i ⊑ e i.
Definition scale_state {I : Type} {H : chsType} (a : R) (d : I -> 'End(H)) :=
  fun i => a%:C *: d i.
Definition point_state {I : eqType} {H : chsType} (i : I) (rho : 'End(H)) :=
  fun j => if j == i then rho else 0.

Section Marginals.
Context {I J : countType} {H K : chsType}.
Definition joint_family := (I * J)%type -> 'End(tensor_space H K).
Definition marginal_left (g : joint_family) : I -> 'End(H) :=
  fun i => sum (fun j => @ptracef2 H H K
    (@default_tchsType H K) (@default_tchsType H K) (g (i,j))).
Definition marginal_right (g : joint_family) : J -> 'End(K) :=
  fun j => sum (fun i => @ptracef1 H K K
    (@default_tchsType H K) (@default_tchsType H K) (g (i,j))).
Definition exact_coupling (d : I -> 'End(H)) (e : J -> 'End(K))
    (g : joint_family) : Prop :=
  state_wf d /\ state_wf e /\ state_wf g /\
  marginal_left g = d /\ marginal_right g = e.
(* Budgets describe subnormalized states only. Even for budget > 1, this
   interface retains state_wf's mass <= 1; no arbitrary-mass extension is
   implicitly claimed. The program logic uses budget 1. *)
Definition partial_coupling (budget : R)
    (d : I -> 'End(H)) (e : J -> 'End(K)) (g : joint_family) : Prop :=
  0 <= budget /\ state_wf d /\ state_wf e /\ state_wf g /\
  mass d <= budget /\ mass e <= budget /\
  state_le (marginal_left g) d /\ state_le (marginal_right g) e /\
  mass d + mass e <= budget + mass g.
Definition product_coupling (d : I -> 'End(H)) (e : J -> 'End(K)) : joint_family :=
  fun ij => if mass d == 0 then 0 else
    ((mass d)^-1)%:C *: tensor_op (d ij.1) (e ij.2).
Definition transport (Q : assertion (I * J)%type (tensor_space H K))
    (d : I -> 'End(H)) (e : J -> 'End(K)) : \bar R :=
  ereal_inf [set v | exists g, exact_coupling d e g /\
    v = expect Q g].
Definition partial_transport
    (Q : assertion (I * J)%type (tensor_space H K))
    (budget : R) (d : I -> 'End(H)) (e : J -> 'End(K)) : \bar R :=
  ereal_inf [set v | exists g, partial_coupling budget d e g /\
    v = expect Q g].

(* Bounded Hermitian potentials on independent marginal spaces. Exact
   transport uses unrestricted signs. With a partial coupling the marginal
   inequalities require nonpositive potentials, and lambda prices the
   lower bound on witness mass. *)
Definition transport_split (A : I -> 'End(H)) (B : J -> 'End(K)) : joint_family :=
  fun ij => tensor_op (A ij.1) (\1 : 'End(K)) +
            tensor_op (\1 : 'End(H)) (B ij.2).
Definition transport_feasible (Q : assertion (I * J)%type (tensor_space H K))
    (A : I -> 'End(H)) (B : J -> 'End(K)) : Prop :=
  bounded (embed A) /\ bounded (embed B) /\ le (embed (transport_split A B)) Q.
Definition partial_transport_feasible (Q : assertion (I * J)%type (tensor_space H K))
    (A : I -> 'End(H)) (B : J -> 'End(K)) (lambda : R) : Prop :=
  bounded (embed A) /\ bounded (embed B) /\
  (forall i, A i ⊑ 0) /\ (forall j, B j ⊑ 0) /\
  0 <= lambda /\ le (shift lambda (embed (transport_split A B))) Q.
Definition partial_transport_dual_value (d : I -> 'End(H)) (e : J -> 'End(K))
    (A : I -> 'End(H)) (B : J -> 'End(K)) (lambda : R) : \bar R :=
  (expect (embed A) d + expect (embed B) e + (lambda * (mass d + mass e - 1))%:E)%E.

(* Compactness is in the trace-norm l1 topology of summable CQ families. *)

(* Transport, marginal and duality theorems are proved below. *)

End Marginals.

(* CouplingBase *)

Lemma tensor_trace_statement  :
  (forall (H K : chsType)
  (A : 'End(H)) (B : 'End(K)),
  \Tr (tensor_op A B) = \Tr A * \Tr B)%R.
Proof.
by move => H K A B;
  apply: tenf_trlf.
Qed.

Lemma tensor_map_positive_statement  :
  (forall (H K : chsType)
  (E : 'CP(H)) (F : 'CP(K)) (X : 'End(tensor_space H K)),
  0%:VF ⊑ X -> 0%:VF ⊑ tensor_map E F X)%R.
Proof.
move => H K E F X HX.
have cp : tensor_map E F \is cpmap.
  exact (@cpmap_tens H H K K (@default_tchsType H K)
    (@default_tchsType H K) E F (@is_cpmap _ _ E) (@is_cpmap _ _ F)).
exact: (@cp_ge0 _ _ (CPMap_Build cp) X HX).
Qed.

Lemma tensor_pairing_statement  :
  (forall (H K : chsType)
  (A : 'End(H)) (B : 'End(K)) (X : 'End(tensor_space H K)),
  \Tr ((tensor_op A (\1 : 'End(K)) + tensor_op (\1 : 'End(H)) B) \o X) =
  \Tr (A \o (@ptracef2 H H K (@default_tchsType H K) (@default_tchsType H K)) X) + \Tr (B \o (@ptracef1 H K K (@default_tchsType H K) (@default_tchsType H K)) X))%R.
Proof.
move => H K A B X.
rewrite linearDl linearD /=.
by rewrite - (@ptracef2_comp1l H H H K (@default_tchsType H K)
  (@default_tchsType H K) (@default_tchsType H K) X A)
  - (@ptracef1_comp1l H K K K (@default_tchsType H K)
  (@default_tchsType H K) (@default_tchsType H K) X B)
  - trlf_ptrace2f - trlf_ptrace1f.
Qed.

Lemma assertion_state_wf_statement (I : countType) (H : chsType)  :
  (forall d : I -> 'End(H),
  state_wf d <-> exists packed : @state I H, forall i, packed i = d i)%R.
Proof.
move => d; split.
- move => wd; exists (state_of_wf wd).
  exact: state_of_wfE.
- move => [packed eqd].
  have -> : d = (fun i => packed i).
    by apply/funext => i; symmetry; apply: eqd.
  exact: vdistr_state_wf packed.
Qed.

Section Matrix.
Context {H : chsType}.
Lemma constant_normalized (rho : 'End(H)) :
  rho \is den1lf -> normalized (fun _ : unit => rho).
Proof.
move => pr;
  split;
  last by rewrite /mass /raw_mass sum_unit (den1lf_trlf pr).
split;
  first by move => [];
  exact: den1lf_psd pr.
split.
- apply: fin_suppf_summable.
  apply: (sub_finite_set (B := [set tt]));
    last exact: finite_set1.
  by move => [] _.
- by rewrite /raw_mass sum_unit (den1lf_trlf pr).
Qed.

End Matrix.

Local Open Scope hspace_scope.
Local Open Scope lfun_scope.
Local Open Scope classical_set_scope.
Local Close Scope ereal_scope.

Lemma point_positive (I : countType) (H : chsType) (i : I) (rho : 'End(H)) :
  rho \is psdlf -> forall j, point_state i rho j \is psdlf.
Proof.
move => pr j;
  rewrite /point_state;
  case: ifP => _;
  [exact: pr|exact: is_psdlf].
Qed.

Lemma point_summable (I : countType) (H : chsType) (i : I) (rho : 'End(H)) :
  summable (@point_state I H i rho).
Proof.
apply: fin_suppf_summable.
apply: (sub_finite_set (B := [set i]));
  last exact: finite_set1.
move => j;
  rewrite /suppf /point_state /=.
case ji : (j == i).
- by move => _;
    exact: eqP ji.
- by rewrite eqxx.
Qed.

Lemma point_mass (I : countType) (H : chsType) (i : I) (rho : 'End(H)) :
  raw_mass (point_state i rho) = Re (\Tr rho).
Proof.
rewrite /raw_mass (fin_supp_sum (S := [fset i]%fset)).
- by move => j;
    rewrite in_fset1 /point_state => /negPf -> ;
    rewrite linear0.
- by rewrite psum1 /point_state eqxx.
Qed.

Lemma expect_point_raw (I : countType) (H : chsType) (P : assertion I H)
  (i : I) (rho : 'End(H)) :
  admissible P -> rho \is psdlf ->
  expect P (point_state i rho) = block_expect (P i) rho.
Proof.
move => HP pr.
rewrite (expect_reference_raw HP (point_positive i pr) (point_summable i rho) (chosen_lower_boundP HP)) /expect_with.
have Hterm j : block_expect (block_shift ( - chosen_lower_bound P) (P j))
    (point_state i rho j) =
    if j == i then block_expect (block_shift ( - chosen_lower_bound P) (P i)) rho else 0%E.
  rewrite /point_state;
  case: eqP => [ -> //|Hji].
  exact: block_zero_trace_statement.
have Hnn := block_shift_expect_nonnegative (chosen_lower_boundP HP i) pr.
rewrite (positive_esum_ext Hterm)
  (positive_esum_one i Hnn)
  block_shift_expect point_mass addeCA - EFinD - mulrDl addrN mul0r adde0.
by [].
Qed.

Local Close Scope hspace_scope.

(* CemeteryStates *)

Definition cemetery_density (H : chsType) : 'FD1(H) :=
  [> (@default_eb H); (@default_eb H) <].

Lemma option_raw_mass {I : countType} {H : chsType}
  (x : 'End(H)) (d : I -> 'End(H)) : summable d ->
  raw_mass (option_extend x d) =
  Re (\Tr x) + raw_mass d.
Proof.
move => sd.
have he : (fun o => \Tr (option_extend x d o)) =
    option_extend (\Tr x) (fun i => \Tr (d i)).
  by apply/funext;
  case => [i|].
rewrite /raw_mass he (option_extend_sum _ (trace_summable sd)).
exact: raddfD.
Qed.

Definition cemetery_state {I : countType} {H : chsType}
  (d : I -> 'End(H)) : option I -> 'End(H) :=
  option_extend ((1 - raw_mass d)%:C *: (cemetery_density H : 'End(H))) d.

Lemma cemetery_state_mass {I : countType} {H : chsType}
  (d : I -> 'End(H)) : summable d ->
  raw_mass (cemetery_state d) = 1.
Proof.
move => sd;
  rewrite /cemetery_state (option_raw_mass _ sd) linearZ /=
  den1f_trlf mulr1 /=.
by rewrite subrK.
Qed.

Lemma cemetery_state_normalized {I : countType} {H : chsType}
  (d : I -> 'End(H)) : state_wf d ->
  normalized (cemetery_state d).
Proof.
move => wd;
  split;
  last exact: cemetery_state_mass wd.2.1.
split.
- case => [i|];
    first exact: wd.1.
  rewrite /cemetery_state /option_extend psdlfE.
  apply: scalev_ge0;
    last by rewrite - psdlfE;
    exact: is_psdlf.
  by rewrite lecR subr_ge0;
    exact: wd.2.2.
  split;
    first exact: option_extend_summable wd.2.1.
  by rewrite cemetery_state_mass //;
    exact: wd.2.1.
Qed.

Lemma option_restrict_wf {I : countType} {H : chsType}
  (d : option I -> 'End(H)) : state_wf d ->
  state_wf (fun i => d (Some i)).
Proof.
move => wd;
  split;
  first by move => i;
  exact: wd.1.
split;
  first exact: option_restrict_summable wd.2.1.
have he : d = option_extend (d None) (fun i => d (Some i)).
  by apply/funext;
  case.
have sm := option_restrict_summable wd.2.1.
have hm := option_raw_mass (d None) sm.
rewrite - he in hm.
apply: (le_trans _ wd.2.2);
  rewrite hm lerDr.
exact: trace_weight_nonnegative (wd.1 None).
Qed.

(* CouplingMarginals *)

Section Fubini.
Context {I J : choiceType} {V : completeNormedModType C}.

Lemma psum_rect {W : zmodType} (f : I * J -> W) (Si : {fset I}) (Sj : {fset J}) :
  psum f [fset ((i, j) : I * J) | i in Si, j in Sj]%fset =
  psum (fun i => psum (fun j => f (i, j)) Sj) Si.
Proof.
rewrite !psum_seq_fsetE;
  under [in RHS]eq_bigr do rewrite psum_seq_fsetE.
rewrite pair_big_dep_cond/=.
under [RHS]eq_bigr do rewrite - surjective_pairing.
by apply: eq_fbigl => i;
  rewrite !inE andbT andbT.
Qed.

Lemma summable_rect_bound (f : I * J -> V) : summable f ->
  exists M, forall Si Sj,
  psum (fun i => psum (fun j => `|f (i, j)|) Sj) Si <= M.
Proof.
move => sf;
  exists `|Summable.build sf| => Si Sj.
rewrite - (psum_rect (fun ij => `|f ij|) Si Sj).
exact: (psum_norm_ler_norm (Summable.build sf)).
Qed.

Lemma summable_curry (f : I * J -> V) : summable f ->
  (forall i, summable (fun j => f (i, j))) /\
  summable (fun i => sum (fun j => f (i, j))).
Proof.
move => sf;
  move: (summable_rect_bound sf) => /pseries_ubounded_cvg [rows [_ [outer _]]].
by split.
Qed.

Lemma sum_curry (f : I * J -> V) : summable f ->
  sum f = sum (fun i => sum (fun j => f (i, j))).
Proof.
move => sf.
transitivity (sum (fun ij : I * J => f (ij.1, ij.2))).
- by apply: eq_sum => [[i j]].
- exact: pseries2_exchange_lim_pair (summable_rect_bound sf).
Qed.

Lemma summable_curry_swap (f : I * J -> V) : summable f ->
  (forall j, summable (fun i => f (i, j))) /\
  summable (fun j => sum (fun i => f (i, j))).
Proof.
move => /summable_rect_bound [M PM].
have rect : exists M, forall Sj Si,
    psum (fun j => psum (fun i => `|f (i, j)|) Si) Sj <= M.
  exists M => Sj Si;
  rewrite /psum exchange_big;
  exact: PM.
move: rect => /pseries_ubounded_cvg [rows [_ [outer _]]].
by split.
Qed.

Lemma sum_curry_swap (f : I * J -> V) : summable f ->
  sum f = sum (fun j => sum (fun i => f (i, j))).
Proof.
move => sf;
  rewrite (sum_curry sf).
exact: pseries2_exchange_lim (summable_rect_bound sf).
Qed.

End Fubini.

Section PartialTrace.
Context {H K : chsType}.
Let HK := @default_tchsType H K.

Lemma ptrace_left_positive (X : 'End(HK)) :
  X \is psdlf -> @ptracef2 H H K HK HK X \is psdlf.
Proof.
rewrite psdlf_h2mx => pos;
  rewrite psdlf_h2mx ptracef2_h2mx.
apply: MxLownerOrder.ptrace2_psd.
have p := psdmx_bimap_closed_gen ((@thmxU H K HK)^*t) pos.
by rewrite adjmxK in p.
Qed.

Lemma ptrace_right_positive (X : 'End(HK)) :
  X \is psdlf -> @ptracef1 H K K HK HK X \is psdlf.
Proof.
rewrite psdlf_h2mx => pos;
  rewrite psdlf_h2mx ptracef1_h2mx.
apply: MxLownerOrder.ptrace1_psd.
have p := psdmx_bimap_closed_gen ((@thmxU H K HK)^*t) pos.
by rewrite adjmxK in p.
Qed.

End PartialTrace.

Section PositiveFamilies.
Context {I : countType} {H K : chsType}.

Lemma summable_same_norm (f : I -> 'End(H)) (g : I -> 'End(K)) :
  summable f -> (forall i, `|g i| = `|f i|) -> summable g.
Proof.
move => [M PM] eqnorm;
  exists M;
  near=>A.
rewrite /psum;
  under eq_bigr do rewrite /normf eqnorm.
near: A;
  exact: PM.
Unshelve.
end_near.
Qed.

End PositiveFamilies.

Section Marginals.
Context {I J : countType} {H K : chsType}.
Let HK := @default_tchsType H K.
Let left_map := @ptracef2 H H K HK HK.
Let right_map := @ptracef1 H K K HK HK.

Lemma left_map_summable (g : I * J -> 'End(HK)) :
  (forall ij, g ij \is psdlf) -> summable g ->
  summable (left_map \o g)%FUN.
Proof.
move => positive sf;
  apply: (summable_same_norm sf) => ij.
by rewrite /left_map !psd_trfnorm ?positive ?ptrace_left_positive// - trlf_ptrace2f.
Qed.

Lemma right_map_summable (g : I * J -> 'End(HK)) :
  (forall ij, g ij \is psdlf) -> summable g ->
  summable (right_map \o g)%FUN.
Proof.
move => positive sf;
  apply: (summable_same_norm sf) => ij.
by rewrite /right_map !psd_trfnorm ?positive ?ptrace_right_positive// - trlf_ptrace1f.
Qed.

Lemma trace_family_summable (g : I * J -> 'End(HK)) :
  (forall ij, g ij \is psdlf) -> summable g ->
  summable (fun ij => \Tr(g ij)).
Proof.
move => positive [M PM];
  exists M;
  near=>A.
rewrite /psum;
  under eq_bigr do rewrite /normf
  (ger0_norm (psdlf_trlf (positive _))) - (psd_trfnorm (positive _)).
near: A;
  exact: PM.
Unshelve.
end_near.
Qed.

Lemma left_marginal_summable (g : I * J -> 'End(HK)) :
  (forall ij, g ij \is psdlf) -> summable g ->
  summable (marginal_left g).
Proof.
move => positive sf;
  exact: (summable_curry (left_map_summable positive sf)).2.
Qed.

Lemma left_marginal_positive (g : I * J -> 'End(HK)) :
  (forall ij, g ij \is psdlf) -> summable g ->
  forall i, marginal_left g i \is psdlf.
Proof.
move => positive sf i;
  rewrite psdlfE.
apply: raw_positive_sum;
  first by move => j;
  apply: ptrace_left_positive.
exact: (summable_curry (left_map_summable positive sf)).1 i.
Qed.

Lemma left_marginal_mass (g : I * J -> 'End(HK)) :
  (forall ij, g ij \is psdlf) -> summable g ->
  raw_mass (marginal_left g) = raw_mass g.
Proof.
move => positive sf;
  rewrite /raw_mass.
congr (Re _).
rewrite (sum_curry (trace_family_summable positive sf)).
apply: eq_sum => i;
  rewrite /marginal_left.
rewrite - (raw_trace_sum ((summable_curry (left_map_summable positive sf)).1 i)).
by apply: eq_sum => j;
  rewrite - trlf_ptrace2f.
Qed.

Lemma right_marginal_summable (g : I * J -> 'End(HK)) :
  (forall ij, g ij \is psdlf) -> summable g ->
  summable (marginal_right g).
Proof.
move => positive sf;
  exact: (summable_curry_swap (right_map_summable positive sf)).2.
Qed.

Lemma right_marginal_positive (g : I * J -> 'End(HK)) :
  (forall ij, g ij \is psdlf) -> summable g ->
  forall j, marginal_right g j \is psdlf.
Proof.
move => positive sf j;
  rewrite psdlfE.
apply: raw_positive_sum;
  first by move => i;
  apply: ptrace_right_positive.
exact: (summable_curry_swap (right_map_summable positive sf)).1 j.
Qed.

Lemma right_marginal_mass (g : I * J -> 'End(HK)) :
  (forall ij, g ij \is psdlf) -> summable g ->
  raw_mass (marginal_right g) = raw_mass g.
Proof.
move => positive sf;
  rewrite /raw_mass.
congr (Re _).
rewrite (sum_curry_swap (trace_family_summable positive sf)).
apply: eq_sum => j;
  rewrite /marginal_right.
rewrite - (raw_trace_sum ((summable_curry_swap (right_map_summable positive sf)).1 j)).
by apply: eq_sum => i;
  rewrite - trlf_ptrace1f.
Qed.

Lemma marginals_mass_statement  :
  (forall (g : (@joint_family I J H K)),
  state_wf g -> mass ((@marginal_left I J H K) g) = mass g /\ mass ((@marginal_right I J H K) g) = mass g)%R.
Proof.
move => g [positive [sf bound]];
  split.
- exact: left_marginal_mass positive sf.
- exact: right_marginal_mass positive sf.
Qed.

Lemma marginals_wf_statement  :
  (forall (g : (@joint_family I J H K)),
  state_wf g -> state_wf ((@marginal_left I J H K) g) /\ state_wf ((@marginal_right I J H K) g))%R.
Proof.
move => g [positive [sf bound]];
  split;
  split.
- exact: left_marginal_positive positive sf.
- split;
    first exact: left_marginal_summable positive sf.
  by rewrite (left_marginal_mass positive sf).
- exact: right_marginal_positive positive sf.
- split;
    first exact: right_marginal_summable positive sf.
  by rewrite (right_marginal_mass positive sf).
Qed.

End Marginals.

(* CouplingProduct *)

Section ScalarMass.
Context {I : countType} {H : chsType}.

Lemma raw_trace_complex (d : I -> 'End(H)) :
  (forall i, d i \is psdlf) -> summable d ->
  sum (fun i => \Tr(d i)) = (raw_mass d)%:C.
Proof.
move => pos sf;
  rewrite (raw_mass_norm pos sf) (raw_trace_sum sf).
symmetry;
  apply: psd_trfnorm.
by rewrite psdlfE;
  exact: raw_positive_sum pos sf.
Qed.

Lemma raw_mass_ge0 (d : I -> 'End(H)) :
  state_wf d -> 0 <= raw_mass d.
Proof.
move => [pos [sf _]];
  rewrite - ler0c.
by rewrite raw_mass_norm// normr_ge0.
Qed.

Lemma raw_mass0 (d : I -> 'End(H)) :
  state_wf d -> raw_mass d = 0 -> d = fun => 0.
Proof.
move => wf md0;
  pose D := state_of_wf wf.
have sm0 : sum D = 0.
  apply/normr0_eq0.
  by rewrite - (raw_mass_norm wf.1 wf.2.1) md0 rmorph0.
apply/funext => i;
  apply/eqP/trlf0_eq0;
  split.
- by rewrite - psdlfE;
    exact: wf.1.
- apply/eqP;
    rewrite eq_le;
    apply/andP;
    split.
  + have t := lef_trlf (vdistr_le_sum D i).
    by move: t;
      rewrite sm0 linear0.
  + exact: psdlf_trlf (wf.1 i).
Qed.

Lemma raw_sumZ (a : C) (d : I -> 'End(H)) : summable d ->
  sum (fun i => a *: d i) = a *: sum d.
Proof.
move => sd;
  change (sum (a *: Summable.build sd) = a *: sum (Summable.build sd)).
exact: summable_sumZ.
Qed.

Lemma raw_mass_scale (a : R) (d : I -> 'End(H)) :
  0 <= a -> (forall i, d i \is psdlf) -> summable d ->
  raw_mass (fun i => a%:C *: d i) = a * raw_mass d.
Proof.
move => a0 pos sd;
  apply: complexI.
have posa : forall i, a%:C *: d i \is psdlf.
  by move => i;
  apply: psdlfZ;
  rewrite ?ler0c.
rewrite (raw_mass_norm posa (summable_funZ _ sd)) raw_sumZ// normrZ.
rewrite ger0_norm ?ler0c// rmorphM.
change (a%:C * `|sum d| = a%:C * (raw_mass d)%:C).
by rewrite (raw_mass_norm pos sd).
Qed.

End ScalarMass.

Section ProductFamily.
Context {I J : countType} {H K : chsType}.
Let HK := @default_tchsType H K.
Let product (d : I -> 'End(H)) (e : J -> 'End(K)) :=
  fun ij : I * J => (d ij.1 \⊗ e ij.2 : 'End(HK)).

Lemma product_summable (d : I -> 'End(H)) (e : J -> 'End(K)) :
  summable d -> summable e -> summable (product d e).
Proof.
move => sd se;
  apply: psum_ubounded_summable.
exists (`|Summable.build sd| * `|Summable.build se|) => A.
apply: (le_trans (y := psum (fun ij => `|product d e ij|)
  [fset ((i, j) : I * J) | i in (fst @` A)%fset, j in (snd @` A)%fset]%fset)).
  apply: psum_ler;
  first by move => ij _;
  exact: normr_ge0.
  apply/fsubsetP => [[i j] ijA];
  rewrite !inE.
  apply/andP;
  split;
  apply/imfsetP;
  by exists (i, j).
rewrite (psum_rect (fun ij => `|product d e ij|)).
rewrite /product /psum;
  under eq_bigr do under eq_bigr do
  rewrite !trfnormE trfnorm_tens.
rewrite - !trfnormE /=.
under eq_bigr do rewrite - mulr_sumr.
rewrite - mulr_suml.
apply: ler_pM => //.
- by apply: sumr_ge0 => i _;
    exact: normr_ge0.
- by apply: sumr_ge0 => i _;
    exact: normr_ge0.
- exact: (psum_norm_ler_norm (Summable.build sd)).
- exact: (psum_norm_ler_norm (Summable.build se)).
Qed.

Lemma product_positive (d : I -> 'End(H)) (e : J -> 'End(K)) :
  (forall i, d i \is psdlf) -> (forall j, e j \is psdlf) ->
  forall ij, product d e ij \is psdlf.
Proof.
by move => posd pose ij;
  apply: tenf_psd.
Qed.

Lemma product_left (d : I -> 'End(H)) (e : J -> 'End(K)) :
  state_wf d -> state_wf e ->
  marginal_left (product d e) =
  fun i => (raw_mass e)%:C *: d i.
Proof.
move => wd we;
  apply/funext => i;
  rewrite /marginal_left /product/=.
under eq_sum do rewrite ptracef2_tens.
have st : summable (fun j => \Tr(e j)).
  apply: psum_ubounded_summable;
  exists `|Summable.build we.2.1| => A.
  rewrite /psum;
  under eq_bigr do rewrite /normf
    (ger0_norm (psdlf_trlf (we.1 _))) - (psd_trfnorm (we.1 _)).
  exact: (psum_norm_ler_norm (Summable.build we.2.1)).
have lin : linear (fun c : C => c *: d i).
  by move => a x y;
  rewrite scalerDl scalerA.
rewrite - (cvg_linearP_sum lin (summable_cvg (f := Summable.build st))).
by rewrite (raw_trace_complex we.1 we.2.1).
Qed.

Lemma product_right (d : I -> 'End(H)) (e : J -> 'End(K)) :
  state_wf d -> state_wf e ->
  marginal_right (product d e) =
  fun j => (raw_mass d)%:C *: e j.
Proof.
move => wd we;
  apply/funext => j;
  rewrite /marginal_right /product/=.
under eq_sum do rewrite ptracef1_tens.
have st : summable (fun i => \Tr(d i)).
  apply: psum_ubounded_summable;
  exists `|Summable.build wd.2.1| => A.
  rewrite /psum;
  under eq_bigr do rewrite /normf
    (ger0_norm (psdlf_trlf (wd.1 _))) - (psd_trfnorm (wd.1 _)).
  exact: (psum_norm_ler_norm (Summable.build wd.2.1)).
have lin : linear (fun c : C => c *: e j).
  by move => a x y;
  rewrite scalerDl scalerA.
rewrite - (cvg_linearP_sum lin (summable_cvg (f := Summable.build st))).
by rewrite (raw_trace_complex wd.1 wd.2.1).
Qed.

Lemma product_marginal_scale (a : C) (g : I * J -> 'End(HK)) :
  (forall ij, g ij \is psdlf) -> summable g ->
  marginal_left (fun ij => a *: g ij) =
  (fun i => a *: marginal_left g i) /\
  marginal_right (fun ij => a *: g ij) =
  (fun j => a *: marginal_right g j).
Proof.
move => pos sg;
  split;
  apply/funext => i.
- rewrite /marginal_left;
    under eq_sum do rewrite linearZ/=.
  exact: raw_sumZ ((summable_curry (left_map_summable pos sg)).1 i).
- rewrite /marginal_right;
    under eq_sum do rewrite linearZ/=.
  exact: raw_sumZ ((summable_curry_swap (right_map_summable pos sg)).1 i).
Qed.

Lemma product_coupling_statement  :
  (forall d e,
  state_wf d -> state_wf e -> mass d = mass e ->
  (@exact_coupling I J H K) d e ((@product_coupling I J H K) d e))%R.
Proof.
move => d e wd we meq;
  rewrite /exact_coupling.
split => //;
  split => //.
case: (@eqP _ (raw_mass d) 0) => [md0|md0].
- have d0 := raw_mass0 wd md0.
  have e0 := raw_mass0 we (eq_trans (esym meq) md0).
  rewrite /product_coupling md0 eqxx.
  have wf0 : state_wf (fun ij : I * J => (0 : 'End(HK))).
    pose z : {vdistr (I * J)%type -> 'End(HK)} := vdistr_zero.
    exact: vdistr_state_wf z.
  split => //;
    split;
    rewrite ?d0 ?e0;
    apply/funext => i;
    rewrite /marginal_left /marginal_right;
    under eq_sum do rewrite linear0;
    exact: summable_sum_cst0.
- have ppos := product_positive wd.1 we.1.
  have psum := product_summable wd.2.1 we.2.1.
  have c0 : (0 <= (raw_mass d)^-1)%R by rewrite invr_ge0;
    exact: raw_mass_ge0 wd.
  have pc : product_coupling d e =
      fun ij => ((raw_mass d)^-1)%:C *: product d e ij.
    by rewrite /product_coupling (negbTE (introN eqP md0)).
  have [ml mr] := product_marginal_scale ((raw_mass d)^-1)%:C ppos psum.
  rewrite (product_left wd we) (product_right wd we) in ml mr.
  have ml' : marginal_left (product_coupling d e) = d.
    rewrite pc ml;
    apply/funext => i.
    by rewrite - meq scalerA - rmorphM mulVf ?(introN eqP md0)// rmorph1 scale1r.
  have mr' : marginal_right (product_coupling d e) = e.
    rewrite pc mr;
    apply/funext => j.
    by rewrite scalerA - rmorphM mulVf ?(introN eqP md0)// rmorph1 scale1r.
  have posc : forall ij, product_coupling d e ij \is psdlf.
    by move => ij;
    rewrite pc;
    apply: psdlfZ;
    rewrite ?ler0c.
  have sc : summable (product_coupling d e).
    by rewrite pc;
    exact: summable_funZ _ psum.
  split;
    last by split.
  split => //;
    split => //.
  by rewrite - (left_marginal_mass posc sc) ml';
    exact: wd.2.2.
Qed.

Lemma exact_exists_statement  :
  (forall d e,
  state_wf d -> state_wf e ->
  ((exists g, (@exact_coupling I J H K) d e g) <-> mass d = mass e))%R.
Proof.
move => d e wd we;
  split.
- move => [g [_ [_ [wg [ml mr]]]]].
  have [ma mb] := marginals_mass_statement wg.
  by rewrite ml in ma;
    rewrite mr in mb;
    exact: eq_trans ma (esym mb).
- move => meq;
    exists (product_coupling d e).
  exact: product_coupling_statement wd we meq.
Qed.

Lemma partial_exists_statement  :
  (forall d e,
  state_wf d -> state_wf e -> exists g, (@partial_coupling I J H K) 1 d e g)%R.
Proof.
move => d e wd we.
have md0 := raw_mass_ge0 wd;
  have me0 := raw_mass_ge0 we.
have ps := product_summable wd.2.1 we.2.1.
have pp := product_positive wd.1 we.1.
have pm : raw_mass (product d e) =
    raw_mass e * raw_mass d.
  rewrite - (left_marginal_mass pp ps) (product_left wd we).
  exact: raw_mass_scale me0 wd.1 wd.2.1.
have wp : state_wf (product d e).
  split => //;
  split => //;
  rewrite pm.
  apply: (le_trans _ wd.2.2).
  rewrite - [X in _ <= X]mul1r;
  apply: ler_wpM2r => //;
  exact: we.2.2.
exists (product d e);
  rewrite /partial_coupling.
split;
  first exact: ler01.
split => //;
  split => //;
  split => //;
  split;
  first exact: wd.2.2.
split;
  first exact: we.2.2.
split.
- rewrite (product_left wd we) => i.
  rewrite - [X in _ ⊑ X]scale1r - subv_ge0 - scalerBl.
  apply: scalev_ge0;
    last by rewrite - psdlfE;
    exact: wd.1.
  rewrite subr_ge0;
    change ((raw_mass e)%:C <= (1 : R)%:C).
  by rewrite lecR;
    exact: we.2.2.
- split.
  + rewrite (product_right wd we) => j.
    rewrite - [X in _ ⊑ X]scale1r - subv_ge0 - scalerBl.
    apply: scalev_ge0;
      last by rewrite - psdlfE;
      exact: we.1.
    rewrite subr_ge0;
      change ((raw_mass d)%:C <= (1 : R)%:C).
    by rewrite lecR;
      exact: wd.2.2.
  + rewrite pm.
    have h1 : (0 <= 1 - raw_mass d)%R by rewrite subr_ge0;
      exact: wd.2.2.
    have h2 : (0 <= 1 - raw_mass e)%R by rewrite subr_ge0;
      exact: we.2.2.
    have h := mulr_ge0 h1 h2.
    move: h;
      rewrite mulrBl !mulrBr !mul1r !mulr1.
    by rewrite subr_ge0 lerBlDr addrAC lerBrDr mulrC.
Qed.

End ProductFamily.

(* CouplingProofs *)

Section MassOrder.
Context {I : countType} {H : chsType}.

Lemma raw_difference_summable (d e : I -> 'End(H)) :
  summable d -> summable e -> summable (fun i => e i - d i).
Proof.
move => sd se;
  exact: summable_funD se (summable_funN sd).
Qed.

Lemma raw_mass_difference (d e : I -> 'End(H)) :
  summable d -> summable e ->
  raw_mass (fun i => e i - d i) =
  raw_mass e - raw_mass d.
Proof.
move => sd se.
rewrite /raw_mass !(raw_trace_sum sd) !(raw_trace_sum se)
  (raw_trace_sum (raw_difference_summable sd se)).
change (Re (\Tr(sum (Summable.build se - Summable.build sd))) =
    Re (\Tr(sum (Summable.build se))) - Re (\Tr(sum (Summable.build sd)))).
by rewrite summable_sumB linearB/= raddfB.
Qed.

Lemma state_le_mass (d e : I -> 'End(H)) :
  state_wf d -> state_wf e ->
  state_le d e -> raw_mass d <= raw_mass e.
Proof.
move => wd we lede;
  rewrite - subr_ge0 - (raw_mass_difference wd.2.1 we.2.1) - ler0c.
have pos : forall i, e i - d i \is psdlf.
  by move => i;
  rewrite psdlfE subv_ge0;
  exact: lede.
by rewrite (raw_mass_norm pos (raw_difference_summable wd.2.1 we.2.1)) normr_ge0.
Qed.

Lemma state_le_mass_eq (d e : I -> 'End(H)) :
  state_wf d -> state_wf e ->
  state_le d e -> raw_mass d = raw_mass e -> d = e.
Proof.
move => wd we lede meq.
have mz : raw_mass (fun i => e i - d i) = 0.
  by rewrite (raw_mass_difference wd.2.1 we.2.1) meq subrr.
have wf : state_wf (fun i => e i - d i).
  split;
  first by move => i;
  rewrite psdlfE subv_ge0;
  exact: lede.
  split;
  first exact: raw_difference_summable wd.2.1 we.2.1.
  by rewrite mz ler01.
have ez := raw_mass0 wf mz.
apply/funext => i;
  have h := congr1 (fun f : I -> 'End(H) => f i) ez.
by apply/esym/eqP;
  rewrite - subr_eq0;
  apply/eqP.
Qed.

End MassOrder.

Section PartialExact.
Context {I J : countType} {H K : chsType}.

Lemma partial_exact_normalized_statement  :
  (forall d e g,
  normalized d -> normalized e ->
  ((@partial_coupling I J H K) 1 d e g <-> (@exact_coupling I J H K) d e g))%R.
Proof.
move => d e g [wd md1] [we me1];
  split.
- move => [_ [_ [_ [wg [_ [_ [leld [lere msum]]]]]]]].
  have [wml wmr] := marginals_wf_statement wg.
  have [mml mmr] := marginals_mass_statement wg.
  have mg1 : raw_mass g = 1.
    apply/eqP;
    rewrite eq_le;
    apply/andP;
    split;
    first exact: wg.2.2.
    move: msum;
    by rewrite md1 me1 lerD2l.
  split => //;
    split => //;
    split => //;
    split.
  + apply: (state_le_mass_eq wml wd leld).
    by rewrite mml mg1 md1.
  + apply: (state_le_mass_eq wmr we lere).
    by rewrite mmr mg1 me1.
- move => [_ [_ [wg [ml mr]]]].
  have [mml mmr] := marginals_mass_statement wg.
  have mg1 : raw_mass g = 1 by rewrite - mml ml md1.
  rewrite /partial_coupling.
  split;
    first exact: ler01.
  split => //;
    split => //;
    split => //;
    split;
    first by rewrite md1.
  split;
    first by rewrite me1.
  split;
    first by rewrite ml => i;
    exact: lexx.
  split;
    first by rewrite mr => j;
    exact: lexx.
  by rewrite md1 me1 mg1.
Qed.

End PartialExact.

(* CouplingTransportBase *)

Section CompactMinimum.
Context {T : ptopologicalType}.
Variable (A : set T) (f : T -> \bar R).

Lemma finite_minimum (x0 : T) (r : seq T) : A x0 ->
  (forall x, x \in r -> A x) ->
  exists x, A x /\ forall y, y \in r -> (f x <= f y)%E.
Proof.
move => Ax0;
  elim: r => [|y r IH] allA.
- by exists x0;
    split => // y;
    rewrite in_nil.
- have Ay : A y by apply: allA;
    rewrite in_cons eqxx.
  have Ar : forall z, z \in r -> A z by move => z zr;
    apply: allA;
    rewrite in_cons zr orbT.
  have [x [Ax xmin']] := IH Ar.
  case: (leP (f y) (f x)) => [yx|xy].
  + exists y;
      split => // z;
      rewrite in_cons => /orP[/eqP -> //|zr].
    exact: le_trans yx (xmin' z zr).
  + exists x;
      split => // z;
      rewrite in_cons => /orP[/eqP -> |zr];
      last exact: xmin'.
    exact: ltW xy.
Qed.

Lemma compact_closed_sublevels_minimum :
  A !=set0 -> compact A ->
  (forall a, closed [set x | (f x <= a)%E]) ->
  exists x, A x /\ f x = ereal_inf (f @` A).
Proof.
move => [x0 Ax0] cA closedf.
have fam : closed_fam_of A A (fun y => A `&` [set x | (f x <= f y)%E]).
  by exists (fun y => [set x | (f x <= f y)%E]) => // y _;
  apply: closedf.
have fi : finI A (fun y => A `&` [set x | (f x <= f y)%E]).
  move => D DA.
  have allA : forall y, y \in D -> A y by move => y yD;
  apply/set_mem;
  exact: DA y yD.
  have [x [Ax xmin]] := finite_minimum Ax0 allA.
  exists x => y yD;
  split => //;
  exact: xmin.
move: cA;
  rewrite compact_In0 => cA.
have [x xmin] := cA _ _ _ fam fi.
have Ax : A x by have [] := xmin x0 Ax0.
exists x;
  split => //;
  apply/eqP;
  rewrite eq_le;
  apply/andP;
  split.
- apply/ereal_infP => z [y Ay <- ];
    exact: (xmin y Ay).2.
- apply: ereal_inf_lbound;
    by exists x.
Qed.

End CompactMinimum.

Section AbsoluteSummability.
Context {I : choiceType} {V W : completeNormedModType C}.

Lemma summable_norm_dom (f : I -> V) (g : I -> W) :
  summable f -> (forall i, `|g i| <= `|f i|) -> summable g.
Proof.
move => sf bound;
  apply: psum_ubounded_summable;
  exists `|Summable.build sf| => A.
apply: (le_trans _ (psum_norm_ler_norm (Summable.build sf) A)).
by rewrite /psum;
  apply: ler_sum => i _;
  exact: bound.
Qed.

Lemma summable_sum_le (f g : I -> C) :
  summable f -> summable g -> (forall i, f i <= g i) -> sum f <= sum g.
Proof.
move => sf sg bound;
  rewrite /sum.
apply: ler_etlim.
- exact: (summable_cvg (f := Summable.build sf)).
- exact: (summable_cvg (f := Summable.build sg)).
  by move => A;
    rewrite /psum;
    apply: ler_sum => i _;
    exact: bound.
Qed.

Lemma raw_positive_le_sum {U : chsType} (f : I -> 'End(U)) :
  (forall i, 0%:VF ⊑ f i) -> summable f -> forall i, f i ⊑ sum f.
Proof.
move => pos sf i;
  apply: lim_gev_near;
  first exact: (summable_cvg (f := Summable.build sf)).
exists [fset i]%fset => // A Ai.
rewrite - [f i]psum1 - (fsetUD_sub Ai) psumU ?fdisjointXD// levDl.
by rewrite /psum sumv_ge0// => j _;
  exact: pos.
Qed.

Lemma raw_positive_psum_le_sum {U : chsType} (f : I -> 'End(U)) :
  (forall i, 0 ⊑ f i) -> summable f -> forall A, psum f A ⊑ sum f.
Proof.
move => pos sf A;
  apply: lim_gev_near;
  first exact: (summable_cvg (f := Summable.build sf)).
exists A => // B AB.
rewrite - (fsetUD_sub AB) psumU ?fdisjointXD// levDl.
by rewrite /psum sumv_ge0// => j _;
  exact: pos.
Qed.

End AbsoluteSummability.

Section MarginalContinuity.
Context {I J : countType} {H K : chsType}.
Let HK := @default_tchsType H K.
Let left := @ptracef2 H H K HK HK.
Let right := @ptracef1 H K K HK HK.

Lemma left_norm_bound (X : 'End(HK)) : `|left X| <= `|X|.
Proof.
by rewrite /left !trfnormE;
  exact: trfnorm_ptracef2.
Qed.

Lemma right_norm_bound (X : 'End(HK)) : `|right X| <= `|X|.
Proof.
by rewrite /right !trfnormE;
  exact: trfnorm_ptrace1.
Qed.

Lemma left_image_summable (g : I * J -> 'End(HK)) :
  summable g -> summable (left \o g)%FUN.
Proof.
move => sg;
  apply: (summable_norm_dom sg) => ij;
  exact: left_norm_bound.
Qed.

Lemma right_image_summable (g : I * J -> 'End(HK)) :
  summable g -> summable (right \o g)%FUN.
Proof.
move => sg;
  apply: (summable_norm_dom sg) => ij;
  exact: right_norm_bound.
Qed.

Definition left_summable (g : {summable (I * J)%type -> 'End(HK)}) :
  {summable I -> 'End(H)} :=
  Summable.build (summable_curry (left_image_summable (summablefP g))).2.

Definition right_summable (g : {summable (I * J)%type -> 'End(HK)}) :
  {summable J -> 'End(K)} :=
  Summable.build (summable_curry_swap (right_image_summable (summablefP g))).2.

Lemma left_summableE g i : left_summable g i = marginal_left g i.
Proof.
by [].
Qed.

Lemma right_summableE g j : right_summable g j = marginal_right g j.
Proof.
by [].
Qed.

Lemma left_summable_linear : linear left_summable.
Proof.
move => a g h;
  apply/summableP => i.
rewrite !left_summableE /= /marginal_left.
under eq_sum do rewrite linearP/=.
have sg := (summable_curry (left_image_summable (summablefP g))).1 i.
have sh := (summable_curry (left_image_summable (summablefP h))).1 i.
change (sum (a *: Summable.build sg + Summable.build sh) =
    a *: sum (Summable.build sg) + sum (Summable.build sh)).
exact: summable_sumP.
Qed.

Lemma right_summable_linear : linear right_summable.
Proof.
move => a g h;
  apply/summableP => j.
rewrite !right_summableE /= /marginal_right.
under eq_sum do rewrite linearP/=.
have sg := (summable_curry_swap (right_image_summable (summablefP g))).1 j.
have sh := (summable_curry_swap (right_image_summable (summablefP h))).1 j.
change (sum (a *: Summable.build sg + Summable.build sh) =
    a *: sum (Summable.build sg) + sum (Summable.build sh)).
exact: summable_sumP.
Qed.

HB.instance Definition _ := GRing.isLinear.Build C _ _ *:%R left_summable left_summable_linear.
HB.instance Definition _ := GRing.isLinear.Build C _ _ *:%R right_summable right_summable_linear.

Lemma left_summable_contraction g : `|left_summable g| <= `|g|.
Proof.
have sg := summablefP g.
have ng := summable_fun_norm sg.
have rows := (summable_curry (left_image_summable sg)).1.
have nrows := (summable_curry ng).1.
have outer := (summable_curry ng).2.
rewrite !summable_norm_sumE (sum_curry ng).
apply: summable_sum_le.
- exact: summable_fun_norm (summablefP (left_summable g)).
- exact: outer.
- move => i;
    rewrite left_summableE /marginal_left.
  apply: (le_trans (summable_sum_ler_norm (Summable.build (rows i)))).
  apply: summable_sum_le.
  + exact: summable_fun_norm (rows i).
  + exact: nrows i.
  + by move => j;
      exact: left_norm_bound.
Qed.

Lemma right_summable_contraction g : `|right_summable g| <= `|g|.
Proof.
have sg := summablefP g.
have ng := summable_fun_norm sg.
have rows := (summable_curry_swap (right_image_summable sg)).1.
have nrows := (summable_curry_swap ng).1.
have outer := (summable_curry_swap ng).2.
rewrite !summable_norm_sumE (sum_curry_swap ng).
apply: summable_sum_le.
- exact: summable_fun_norm (summablefP (right_summable g)).
- exact: outer.
- move => j;
    rewrite right_summableE /marginal_right.
  apply: (le_trans (summable_sum_ler_norm (Summable.build (rows j)))).
  apply: summable_sum_le.
  + exact: summable_fun_norm (rows j).
  + exact: nrows j.
  + by move => i;
      exact: right_norm_bound.
Qed.

Lemma left_summable_continuous : continuous left_summable.
Proof.
apply/bounded_linear_continuous/linear_boundedP.
near=>r => g.
apply: (le_trans (left_summable_contraction g)).
rewrite - [X in X <= _]mul1r ler_wpM2r//.
Unshelve.
end_near.
Qed.

Lemma right_summable_continuous : continuous right_summable.
Proof.
apply/bounded_linear_continuous/linear_boundedP.
near=>r => g.
apply: (le_trans (right_summable_contraction g)).
rewrite - [X in X <= _]mul1r ler_wpM2r//.
Unshelve.
end_near.
Qed.

Lemma marginal_left_component_trace (g : I * J -> 'End(HK)) :
  state_wf g -> forall i j,
  \Tr(g (i, j)) <= \Tr(marginal_left g i).
Proof.
move => wf i j;
  rewrite (trlf_ptrace2f (g (i, j))).
apply: lef_trlf.
apply: raw_positive_le_sum.
- by move => k;
    rewrite - psdlfE;
    apply: ptrace_left_positive;
    exact: wf.1.
- exact: (summable_curry (left_map_summable wf.1 wf.2.1)).1 i.
Qed.

Lemma marginal_right_component_trace (g : I * J -> 'End(HK)) :
  state_wf g -> forall i j,
  \Tr(g (i, j)) <= \Tr(marginal_right g j).
Proof.
move => wf i j;
  rewrite (trlf_ptrace1f (g (i, j))).
apply: lef_trlf.
apply: raw_positive_le_sum.
- by move => k;
    rewrite - psdlfE;
    apply: ptrace_right_positive;
    exact: wf.1.
- exact: (summable_curry_swap (right_map_summable wf.1 wf.2.1)).1 j.
Qed.

End MarginalContinuity.

Section Restriction.
Context {I : countType} {H : chsType}.

Definition mask (p : I -> bool) (d : I -> 'End(H)) := fun i => if p i then d i else 0.

Lemma mask_summable p (d : I -> 'End(H)) : summable d -> summable (mask p d).
Proof.
move => sd;
  apply: (summable_norm_dom sd) => i.
by rewrite /mask;
  case: ifP => _//;
  rewrite normr0.
Qed.

Lemma mask_positive p (d : I -> 'End(H)) :
  (forall i, d i \is psdlf) -> forall i, mask p d i \is psdlf.
Proof.
by move => pos i;
  rewrite /mask;
  case: ifP => _//;
  rewrite psdlfE.
Qed.

Lemma mask_wf p (d : I -> 'End(H)) : state_wf d ->
  state_wf (mask p d).
Proof.
move => wd;
  have sp := mask_summable p wd.2.1.
have pp := mask_positive p wd.1.
split => //;
  split => //.
apply: (le_trans _ wd.2.2).
rewrite - (lecR _ _) (raw_mass_norm pp sp) (raw_mass_norm wd.1 wd.2.1).
have posp : sum (mask p d) \is psdlf by rewrite psdlfE;
  exact: raw_positive_sum pp sp.
have posd : sum d \is psdlf by rewrite psdlfE;
  exact: raw_positive_sum wd.1 wd.2.1.
rewrite (psd_trfnorm posp) (psd_trfnorm posd).
apply: lef_trlf.
rewrite - subv_ge0 - (summable_sumB (Summable.build wd.2.1) (Summable.build sp)).
have pdiff : forall i, d i - mask p d i \is psdlf.
  move => i;
  rewrite /mask;
  case: (p i).
- rewrite subrr.
    change ((0 : 'End(H)) \is psdlf).
    exact: is_psdlf.
- by rewrite subr0;
    exact: wd.1.
  exact: raw_positive_sum pdiff (raw_difference_summable sp wd.2.1).
Qed.

End Restriction.

Section SummableTails.
Context {I : choiceType} {V : completeNormedModType C}.

Lemma head_norm_summable (f : I -> V) (S : {fset I}) : summable f ->
  summable (fun i => if i \in S then `|f i| else 0).
Proof.
move => sf;
  apply: (summable_norm_dom (summable_fun_norm sf)) => i.
by case: ifP => _;
  rewrite ?normr0 ?normr_ge0 ?ler_norm.
Qed.

Lemma tail_norm_summable (f : I -> V) (S : {fset I}) : summable f ->
  summable (fun i => if i \in S then 0 else `|f i|).
Proof.
move => sf;
  apply: (summable_norm_dom (summable_fun_norm sf)) => i.
by case: ifP => _;
  rewrite ?normr0 ?normr_ge0 ?ler_norm.
Qed.

Lemma sum_head_norm (f : I -> V) (S : {fset I}) :
  sum (fun i => if i \in S then `|f i| else 0) = psum (fun i => `|f i|) S.
Proof.
have hs : forall i, i \notin S -> (if i \in S then `|f i| else 0) = 0.
  by move => i /negbTE -> .
rewrite (fin_supp_sum hs).
rewrite /psum;
  apply: eq_bigr => i _.
by rewrite (valP i).
Qed.

Lemma sum_tail_norm (f : I -> V) (S : {fset I}) : summable f ->
  sum (fun i => if i \in S then 0 else `|f i|) =
  sum (fun i => `|f i|) - psum (fun i => `|f i|) S.
Proof.
move => sf;
  rewrite - (sum_head_norm f S).
have en : (fun i => if i \in S then 0 else `|f i|) =
    (Summable.build (summable_fun_norm sf) -
      Summable.build (head_norm_summable S sf)).
  by apply/funext => i;
  rewrite /=;
  case: ifP => _;
  rewrite ?subrr ?subr0.
rewrite en summable_sumB;
  reflexivity.
Qed.

Lemma summable_tail_small (f : I -> V) : summable f ->
  forall eps : C, 0 < eps -> exists S : {fset I},
  sum (fun i => if i \in S then 0 else `|f i|) < eps.
Proof.
move => sf eps pe.
have cv : (psum (fun i => `|f i|)) @ totally -->
    sum (fun i => `|f i|).
  change ((psum (fun i => `|(Summable.build sf) i|)) @ totally -->
    sum (fun i => `|(Summable.build sf) i|)).
  rewrite - summable_norm_sumE.
  change ((psum (fun i => `|(Summable.build sf) i|)) @ totally -->
    summable_norm (Summable.build sf)).
  rewrite summable_normE.
  apply: summable_norm_cvg.
move: cv => /cvgrPdist_lt/(_ eps pe) [S _ PS].
exists S;
  rewrite sum_tail_norm//.
have nn : 0 <= sum (fun i => `|f i|) - psum (fun i => `|f i|) S.
  rewrite subr_ge0.
  change (psum (fun i => `|(Summable.build sf) i|) S <=
    sum (fun i => `|(Summable.build sf) i|)).
  rewrite - summable_norm_sumE;
  exact: psum_norm_ler_norm.
have h := PS S (fsubset_refl S).
move: h;
  rewrite /=.
by rewrite (ger0_norm nn).
Qed.

End SummableTails.

Section MaskMass.
Context {I : countType} {H : chsType}.
Lemma mask_trace_norm p (d : I -> 'End(H)) : state_wf d ->
  sum (fun i => if p i then `|d i| else 0) = (raw_mass (mask p d))%:C.
Proof.
move => wd;
  rewrite - (raw_trace_complex (mask_positive p wd.1) (mask_summable p wd.2.1)).
apply: eq_sum => i;
  rewrite /mask;
  case: (p i).
- exact: psd_trfnorm (wd.1 i).
- by rewrite linear0.
Qed.
End MaskMass.

Section MaskMarginals.
Context {I J : countType} {H K : chsType}.
Let HK := @default_tchsType H K.

Lemma mask_marginal_left p (g : I * J -> 'End(HK)) :
  marginal_left (mask (fun ij : I * J => p ij.1) g) =
  mask p (marginal_left g).
Proof.
apply/funext => i;
  rewrite /marginal_left /mask /=.
case: (p i) => //.
under eq_sum do rewrite linear0.
exact: summable_sum_cst0.
Qed.

Lemma mask_marginal_right p (g : I * J -> 'End(HK)) :
  marginal_right (mask (fun ij : I * J => p ij.2) g) =
  mask p (marginal_right g).
Proof.
apply/funext => j;
  rewrite /marginal_right /mask /=.
case: (p j) => //.
under eq_sum do rewrite linear0.
exact: summable_sum_cst0.
Qed.

Lemma mask_left_mass_le p d (g : I * J -> 'End(HK)) :
  state_wf d -> state_wf g ->
  state_le (marginal_left g) d ->
  raw_mass (mask (fun ij : I * J => p ij.1) g) <=
  raw_mass (mask p d).
Proof.
move => wd wg ld.
have wmg := mask_wf (fun ij : I * J => p ij.1) wg.
rewrite - (marginals_mass_statement wmg).1 mask_marginal_left.
apply: (state_le_mass (mask_wf p (marginals_wf_statement wg).1) (mask_wf p wd)).
move => i;
  rewrite /mask;
  case: (p i);
  first exact: ld.
  exact: lexx.
Qed.

Lemma mask_right_mass_le p e (g : I * J -> 'End(HK)) :
  state_wf e -> state_wf g ->
  state_le (marginal_right g) e ->
  raw_mass (mask (fun ij : I * J => p ij.2) g) <=
  raw_mass (mask p e).
Proof.
move => we wg rd.
have wmg := mask_wf (fun ij : I * J => p ij.2) wg.
rewrite - (marginals_mass_statement wmg).2 mask_marginal_right.
apply: (state_le_mass (mask_wf p (marginals_wf_statement wg).2) (mask_wf p we)).
move => j;
  rewrite /mask;
  case: (p j);
  first exact: rd.
  exact: lexx.
Qed.
End MaskMarginals.

Section FiniteDomination.

Context {I J : countType} {H K : chsType}.
Let HK := @default_tchsType H K.
Let joint := {ptws (I * J)%type -> 'End(HK)}.
Let left := @ptracef2 H H K HK HK.
Let right := @ptracef1 H K K HK HK.

Definition finite_dominated (d : I -> 'End(H)) (e : J -> 'End(K)) (g : joint) :=
  (forall ij, g ij \is psdlf) /\
  (forall i A, psum (fun j => left (g (i, j))) A ⊑ d i) /\
  (forall j A, psum (fun i => right (g (i, j))) A ⊑ e j).

Lemma left_psum_continuous i (A : {fset J}) :
  continuous (fun g : joint => psum (fun j => left (g (i, j))) A).
Proof.
rewrite /psum;
  apply: sum_continuous => j _.
change (continuous (left \o (fun g : joint => g (i, val j)))%FUN).
move => g;
  apply: continuous_comp;
  first exact: (@proj_continuous _ _ (i, val j) g).
exact: ptracef2_continuous.
Qed.

Lemma right_psum_continuous j (A : {fset I}) :
  continuous (fun g : joint => psum (fun i => right (g (i, j))) A).
Proof.
rewrite /psum;
  apply: sum_continuous => i _.
change (continuous (right \o (fun g : joint => g (val i, j)))%FUN).
move => g;
  apply: continuous_comp;
  first exact: (@proj_continuous _ _ (val i, j) g).
exact: ptracef1_continuous.
Qed.

Lemma closed_finite_dominated d e : closed [set g : joint | finite_dominated d e g].
Proof.
have -> : [set g : joint | finite_dominated d e g] =
    (\bigcap_ij [set g : joint | g ij \is psdlf]) `&`
    ((\bigcap_i \bigcap_A [set g : joint | psum (fun j => left (g (i, j))) A ⊑ d i]) `&`
      (\bigcap_j \bigcap_A [set g : joint | psum (fun i => right (g (i, j))) A ⊑ e j])).
  rewrite predeqE => g;
  rewrite /finite_dominated;
  split => [[pos [ld re]]|[pos [ld re]]].
- split;
    first by move => ij _;
    exact: pos.
    split;
    first by move => i _ A _;
    exact: ld.
    by move => j _ A _;
    exact: re.
- split;
    first by move => ij;
    apply: pos.
    split;
    first by move => i A;
    apply: ld.
    by move => j A;
    apply: re.
  apply: closedI.
- apply: closed_bigI => ij _.
  apply: (@closed_comp [the topologicalType of joint]
    [the topologicalType of 'End(HK)] (fun g => g ij) [set X | X \is psdlf]).
- move => g _.
    apply: (@proj_continuous _ _ ij g).
- exact: closed_psdlf.
- apply: closedI.
  + apply: closed_bigI => i _;
      apply: closed_bigI => A _.
    apply: (@closed_comp [the topologicalType of joint]
      [the topologicalType of 'End(H)]
      (fun g => psum (fun j => left (g (i, j))) A) [set X | X ⊑ d i]).
    * move => g _;
        apply: left_psum_continuous.
    * exact: closed_lef.
  + apply: closed_bigI => j _;
      apply: closed_bigI => A _.
    apply: (@closed_comp [the topologicalType of joint]
      [the topologicalType of 'End(K)]
      (fun g => psum (fun i => right (g (i, j))) A) [set X | X ⊑ e j]).
    * move => g _;
        apply: right_psum_continuous.
    * exact: closed_lef.
Qed.

Lemma compact_density_blocks : compact [set X : 'End(HK) | X \is denlf].
Proof.
apply: (subclosed_compact _ (compact_norm_le (V := 'End(HK)) (e := (1 : C))));
  first exact: closed_denlf.
move => X /=PX;
  rewrite trfnormE;
  exact: trfnorm_den PX.
Qed.

Lemma finite_dominated_density d e : state_wf d ->
  forall g : joint, finite_dominated d e g -> forall ij, g ij \is denlf.
Proof.
move => wd g [pos [ld rd]] [i j].
apply/denlfP;
  split;
  first exact: pos.
have h := ld i [fset j]%fset;
  rewrite psum1 in h.
apply: (le_trans _ (denlf_trlf (component_density (state_of_wf wd) i))).
rewrite (trlf_ptrace2f (g (i, j)));
  exact: lef_trlf h.
Qed.

Lemma compact_finite_dominated d e : state_wf d ->
  compact [set g : joint | finite_dominated d e g].
Proof.
move => wd.
apply: (subclosed_compact _
  (@tychonoff _ (fun _ : I * J => [the topologicalType of 'End(HK)])
    (fun _ => [set X | X \is denlf]) (fun _ => compact_density_blocks)));
    first exact: closed_finite_dominated.
move => g fg ij.
exact: (@finite_dominated_density d e wd g fg ij).
Qed.

Lemma finite_dominated_trace_rect d e (g : joint) : finite_dominated d e g ->
  forall Si Sj, psum (fun i => psum (fun j => \Tr (g (i, j))) Sj) Si <=
  psum (fun i => \Tr (d i)) Si.
Proof.
move => [pos [ld rd]] Si Sj;
  rewrite /psum;
  apply: ler_sum => i _.
have h := lef_trlf (ld (val i) Sj).
move: h;
  rewrite /psum linear_sum /=.
by under eq_bigr do rewrite /left - trlf_ptrace2f.
Qed.

Lemma finite_dominated_trace_bound d e : state_wf d ->
  forall g : joint, finite_dominated d e g ->
  forall A, psum (fun ij => \Tr (g ij)) A <= 1.
Proof.
move => wd g fg A.
pose Si := [fset ij.1 | ij in A]%fset.
pose Sj := [fset ij.2 | ij in A]%fset.
pose B := [fset ((i, j) : I * J) | i in Si, j in Sj]%fset.
have AB : (A `<=` B)%fset.
  apply/fsubsetP => ij hij;
  apply/imfset2P.
  exists ij.1;
  first by apply/imfsetP;
  exists ij.
  exists ij.2;
  first by apply/imfsetP;
  exists ij.
  exact: surjective_pairing.
apply: (le_trans (y := psum (fun ij => \Tr (g ij)) B)).
- apply: psum_ler => // ij _;
    exact: psdlf_trlf (fg.1 ij).
  rewrite /B psum_rect.
  apply: (le_trans (finite_dominated_trace_rect fg Si Sj)).
  have h := lef_trlf (psum_vdistr_lev_sum (state_of_wf wd) Si).
  have hm := mass_le1 (state_of_wf wd).
  rewrite mass_trace in hm.
  apply: (le_trans _ hm).
  move: h;
    by rewrite /psum linear_sum /=.
Qed.

Lemma finite_dominated_wf d e : state_wf d ->
  forall g : joint, finite_dominated d e g -> state_wf g.
Proof.
move => wd g fg.
have pos : forall ij, 0%:VF ⊑ g ij by move => ij;
  rewrite - psdlfE;
  exact: fg.1.
exact: (vdistr_state_wf (of_trace_bound pos
  (@finite_dominated_trace_bound d e wd g fg))).
Qed.

Lemma finite_dominated_marginals d e : state_wf d ->
  forall g : joint, finite_dominated d e g ->
  state_le (marginal_left g) d /\
  state_le (marginal_right g) e.
Proof.
move => wd g fg;
  have wg := @finite_dominated_wf d e wd g fg.
split.
- move => i;
    change (sum (fun j => left (g (i, j))) ⊑ d i).
  apply: lim_lev_near.
  + have si : summable (fun j => left (g (i, j))) :=
      (summable_curry (left_image_summable wg.2.1)).1 i.
    apply: (summable_cvg (f := Summable.build si)).
  + by apply: nearW => A;
      exact: fg.2.1.
- move => j;
    change (sum (fun i => right (g (i, j))) ⊑ e j).
  apply: lim_lev_near.
  + have sj : summable (fun i => right (g (i, j))) :=
      (summable_curry_swap (right_image_summable wg.2.1)).1 j.
    apply: (summable_cvg (f := Summable.build sj)).
  + by apply: nearW => A;
      exact: fg.2.2.
Qed.

Lemma marginals_finite_dominated d e (g : joint) :
  state_wf g ->
  state_le (marginal_left g) d ->
  state_le (marginal_right g) e -> finite_dominated d e g.
Proof.
move => wg ld rd;
  split;
  first exact: wg.1.
split.
- move => i A;
    apply: (le_trans _ (ld i)).
  apply: raw_positive_psum_le_sum.
  + by move => j;
      rewrite - psdlfE;
      exact: ptrace_left_positive (wg.1 (i, j)).
  + exact: (summable_curry (left_image_summable wg.2.1)).1 i.
- move => j A;
    apply: (le_trans _ (rd j)).
  apply: raw_positive_psum_le_sum.
  + by move => i;
      rewrite - psdlfE;
      exact: ptrace_right_positive (wg.1 (i, j)).
  + exact: (summable_curry_swap (right_image_summable wg.2.1)).1 j.
Qed.

Lemma finite_dominated_tail_rect d e : state_wf d ->
  state_wf e -> forall g : joint, finite_dominated d e g ->
  forall (Si : {fset I}) (Sj : {fset J}),
  sum (fun ij : I * J => if ij \in (Si `*` Sj)%fset then 0 else `|g ij|) <=
  sum (fun i => if i \in Si then 0 else `|d i|) +
  sum (fun j => if j \in Sj then 0 else `|e j|).
Proof.
move => wd we g fg Si Sj.
have wg := @finite_dominated_wf d e wd g fg.
have [ld rd] := @finite_dominated_marginals d e wd g fg.
pose r := fun ij : I * J => if ij.1 \in Si then 0 else `|g ij|.
pose c := fun ij : I * J => if ij.2 \in Sj then 0 else `|g ij|.
have sr : summable r.
  apply: (summable_norm_dom (summable_fun_norm wg.2.1)) => ij.
  by rewrite /r;
  case: ifP => _;
  rewrite ?normr0 ?normr_ge0 ?ler_norm.
have sc : summable c.
  apply: (summable_norm_dom (summable_fun_norm wg.2.1)) => ij.
  by rewrite /c;
  case: ifP => _;
  rewrite ?normr0 ?normr_ge0 ?ler_norm.
have rb : sum r <= sum (fun i => if i \in Si then 0 else `|d i|).
  have h := mask_left_mass_le (fun i => i \notin Si) wd wg ld.
  rewrite - (lecR _ _) in h.
  rewrite - (mask_trace_norm (fun ij : I * J => ij.1 \notin Si) wg)
    - (mask_trace_norm (fun i => i \notin Si) wd) in h.
  have er : sum (fun ij : I * J => if ij.1 \notin Si then `|g ij| else 0) = sum r.
    apply: eq_sum => ij;
    by rewrite /r;
    case: (ij.1 \in Si).
  have ed : sum (fun i => if i \notin Si then `|d i| else 0) =
      sum (fun i => if i \in Si then 0 else `|d i|).
    apply: eq_sum => i;
    by case: (i \in Si).
  by rewrite er ed in h.
have cb : sum c <= sum (fun j => if j \in Sj then 0 else `|e j|).
  have h := mask_right_mass_le (fun j => j \notin Sj) we wg rd.
  rewrite - (lecR _ _) in h.
  rewrite - (mask_trace_norm (fun ij : I * J => ij.2 \notin Sj) wg)
    - (mask_trace_norm (fun j => j \notin Sj) we) in h.
  have ec : sum (fun ij : I * J => if ij.2 \notin Sj then `|g ij| else 0) = sum c.
    apply: eq_sum => ij;
    by rewrite /c;
    case: (ij.2 \in Sj).
  have ee : sum (fun j => if j \notin Sj then `|e j| else 0) =
      sum (fun j => if j \in Sj then 0 else `|e j|).
    apply: eq_sum => j;
    by case: (j \in Sj).
  by rewrite ec ee in h.
apply: (le_trans (y := sum r + sum c));
  last exact: lerD rb cb.
rewrite - (summable_sumD (Summable.build sr) (Summable.build sc)).
apply: summable_sum_le.
- exact: tail_norm_summable _ wg.2.1.
- exact: summablefP.
- move => ij;
    rewrite /= /r /c in_fsetM.
  by case: (ij.1 \in Si);
    case: (ij.2 \in Sj);
    rewrite /= ?addr0 ?add0r ?lerDl ?normr_ge0.
Qed.

Lemma finite_dominated_uniform_tail d e : state_wf d ->
  state_wf e -> forall eps : C, 0 < eps ->
  exists S : {fset I * J}, forall g : joint, finite_dominated d e g ->
  sum (fun ij => if ij \in S then 0 else `|g ij|) < eps.
Proof.
move => wd we eps pe.
have pe2 : 0 < eps / 2 by rewrite divr_gt0// ltr0n.
case: (summable_tail_small wd.2.1 pe2) => Si di.
case: (summable_tail_small we.2.1 pe2) => Sj ej.
exists (Si `*` Sj)%fset => g fg.
apply: (le_lt_trans (@finite_dominated_tail_rect d e wd we g fg Si Sj)).
have h := ltrD di ej.
by move: h;
  rewrite - splitr.
Qed.

End FiniteDomination.

(* CemeteryCoupling *)

Section PairExtension.
Context {I J : countType} {V : completeNormedModType C}.
Definition live_pair (ij : I * J) : option I * option J :=
  (Some ij.1, Some ij.2).
Definition decode_live_pair (ij : option I * option J) : option (I * J) :=
  match ij with (Some i, Some j) => Some (i, j) | _ => None end.
Lemma live_pair_pcancel : pcancel live_pair decode_live_pair.
Proof.
by case.
Qed.
Lemma live_pair_ocancel : ocancel decode_live_pair live_pair.
Proof.
by move => [[i|] [j|]].
Qed.
Definition extend_live_pair (g : I * J -> V) (ij : option I * option J) : V :=
  match decode_live_pair ij with Some x => g x | None => 0 end.
Lemma extend_live_pairK (g : I * J -> V) :
  (extend_live_pair g \o live_pair)%FUN = g.
Proof.
by apply/funext => [[i j]].
Qed.
Lemma extend_live_pair_summable (g : I * J -> V) :
  summable g -> summable (extend_live_pair g).
Proof.
move => sg.
apply/(proj1 (@reindex_summableP
  [the choiceType of (option I * option J)%type] [the choiceType of (I * J)%type]
  R C V live_pair decode_live_pair live_pair_pcancel live_pair_ocancel
  (extend_live_pair g) _)).
- by move => [[i|] [j|]].
- by rewrite extend_live_pairK.
Qed.
Lemma extend_live_pair_sum (g : I * J -> V) :
  summable g -> sum (extend_live_pair g) = sum g.
Proof.
move => sg.
have hz : forall ij, decode_live_pair ij = None -> extend_live_pair g ij = 0
  by move => [[i|] [j|]].
have hs : summable ((extend_live_pair g \o live_pair)%FUN)
  by rewrite extend_live_pairK.
have he := @sum_reindex
  [the choiceType of (option I * option J)%type] [the choiceType of (I * J)%type]
  R C V live_pair decode_live_pair live_pair_pcancel live_pair_ocancel
  (extend_live_pair g) hz hs.
by rewrite extend_live_pairK in he.
Qed.
Definition restrict_live_pair (g : option I * option J -> V) : I * J -> V :=
  fun ij => g (live_pair ij).
Lemma restrict_live_pair_summable (g : option I * option J -> V) :
  summable g -> summable (restrict_live_pair g).
Proof.
move => sg.
have sl : summable (extend_live_pair (restrict_live_pair g)).
  apply: (@summable_norm_dom [the choiceType of (option I * option J)%type]
    V V g (extend_live_pair (restrict_live_pair g)) sg).
  move => [[i|] [j|]];
    by rewrite /extend_live_pair /decode_live_pair /restrict_live_pair /live_pair /= ?normr0.
have hz : forall ij, decode_live_pair ij = None ->
    extend_live_pair (restrict_live_pair g) ij = 0 by move => [[i|] [j|]].
rewrite - [restrict_live_pair g]extend_live_pairK.
exact: (proj2 (@reindex_summableP
  [the choiceType of (option I * option J)%type] [the choiceType of (I * J)%type]
  R C V live_pair decode_live_pair live_pair_pcancel live_pair_ocancel
  (extend_live_pair (restrict_live_pair g)) hz)) sl.
Qed.
End PairExtension.

Lemma option_sumE {T : choiceType} {V : completeNormedModType C}
  (f : option T -> V) : summable f ->
  sum f = f None + sum (fun i => f (Some i)).
Proof.
move => sf;
  have ss := option_restrict_summable sf.
have he : f = option_extend (f None) (fun i => f (Some i))
  by apply/funext;
  case.
rewrite {1}he;
  exact: option_extend_sum ss.
Qed.

Section PairState.
Context {I J : countType} {H : chsType}.
Lemma extend_live_pair_mass (g : I * J -> 'End(H)) : summable g ->
  raw_mass (extend_live_pair g) = raw_mass g.
Proof.
move => sg.
have he : (fun ij => \Tr (extend_live_pair g ij)) =
    extend_live_pair (fun ij => \Tr (g ij)).
  apply/funext;
  move => ij;
  case: ij => [oi oj];
  case: oi => [i|];
  case: oj => [j|];
    by rewrite /extend_live_pair /decode_live_pair /= ?linear0.
by rewrite /raw_mass he (extend_live_pair_sum (trace_summable sg)).
Qed.
Lemma extend_live_pair_wf (g : I * J -> 'End(H)) :
  state_wf g -> state_wf (extend_live_pair g).
Proof.
move => wg;
  split.
- move => [[i|] [j|]];
    rewrite /extend_live_pair /decode_live_pair /=;
    first exact: wg.1;
    by rewrite psdlfE.
- split;
    first exact: extend_live_pair_summable wg.2.1.
  rewrite (extend_live_pair_mass wg.2.1);
    exact: wg.2.2.
Qed.
Lemma live_maskE (g : option I * option J -> 'End(H)) :
  mask (fun ij : option I * option J => (ij.1 != None) && (ij.2 != None)) g =
  extend_live_pair (restrict_live_pair g).
Proof.
apply/funext;
  move => ij;
  case: ij => [oi oj];
  case: oi => [i|];
  case: oj => [j|];
  by rewrite /mask /extend_live_pair /decode_live_pair
  /restrict_live_pair /live_pair /=.
Qed.
Lemma restrict_live_pair_wf (g : option I * option J -> 'End(H)) :
  state_wf g -> state_wf (restrict_live_pair g).
Proof.
move => wg.
have sg := restrict_live_pair_summable wg.2.1.
have wm := mask_wf (fun ij : option I * option J => (ij.1 != None) && (ij.2 != None)) wg.
rewrite live_maskE in wm.
split;
  first by move => [i j];
  exact: wg.1.
split => //.
by rewrite - (extend_live_pair_mass sg);
  exact: wm.2.2.
Qed.
End PairState.

Section PairSummation.
Context {I J : countType} {V : completeNormedModType C}.
Lemma sum_pair_options (f : option I * option J -> V) : summable f ->
  sum f = f (None, None) + sum (fun j => f (None, Some j)) +
  sum (fun i => f (Some i, None)) + sum (restrict_live_pair f).
Proof.
move => sf.
have rows := summable_curry sf.
have cols := summable_curry_swap sf.
have sl := restrict_live_pair_summable sf.
have lives := summable_curry sl.
have cross := option_restrict_summable (cols.1 None).
rewrite (sum_curry sf) (option_sumE rows.2) (option_sumE (rows.1 None)).
have he : (fun i => sum (fun oj => f (Some i, oj))) =
  (Summable.build cross + Summable.build lives.2 : {summable I -> V}).
  apply/funext => i;
  rewrite summableE.
  exact: option_sumE (rows.1 (Some i)).
rewrite he summable_sumD - (sum_curry sl).
by rewrite addrA.
Qed.
End PairSummation.

Section PairMass.
Context {I J : countType} {H : chsType}.
Lemma mass_pair_options (g : option I * option J -> 'End(H)) : summable g ->
  raw_mass g = Re (\Tr(g (None, None))) +
  raw_mass (fun j => g (None, Some j)) +
  raw_mass (fun i => g (Some i, None)) +
  raw_mass (restrict_live_pair g).
Proof.
move => sg;
  rewrite /raw_mass (sum_pair_options (trace_summable sg)) !raddfD.
by [].
Qed.
End PairMass.

Lemma option_raw_massE {I : countType} {H : chsType} (f : option I -> 'End(H)) :
  summable f -> raw_mass f = Re (\Tr(f None)) + raw_mass (fun i => f (Some i)).
Proof.
move => sf;
  by rewrite /raw_mass (option_sumE (trace_summable sf)) raddfD.
Qed.

Section MarginalRestriction.
Context {I J : countType} {H K : chsType}.
Local Notation HK := (@default_tchsType H K).
Lemma restrict_left_formula (g : option I * option J -> 'End(HK)) i :
  state_wf g ->
  marginal_left g (Some i) =
  trace_right (g (Some i, None)) +
  marginal_left (restrict_live_pair g) i.
Proof.
move => wg.
have sr := (summable_curry (left_map_summable wg.1 wg.2.1)).1 (Some i).
rewrite /marginal_left (option_sumE sr).
by [].
Qed.
Lemma restrict_right_formula (g : option I * option J -> 'End(HK)) j :
  state_wf g ->
  marginal_right g (Some j) =
  trace_left (g (None, Some j)) +
  marginal_right (restrict_live_pair g) j.
Proof.
move => wg.
have sr := (summable_curry_swap (right_map_summable wg.1 wg.2.1)).1 (Some j).
rewrite /marginal_right (option_sumE sr).
by [].
Qed.
Lemma cemetery_restrict_left d e (g : option I * option J -> 'End(HK)) :
  exact_coupling (cemetery_state d) (cemetery_state e) g ->
  state_le (marginal_left (restrict_live_pair g)) d.
Proof.
move => [_ [_ [wg [ml mr]]]] i.
have hi := restrict_left_formula i wg.
rewrite ml /cemetery_state /option_extend /= in hi.
rewrite - subv_ge0 hi addrK - psdlfE.
exact: ptrace_left_positive (wg.1 (Some i, None)).
Qed.
Lemma cemetery_restrict_right d e (g : option I * option J -> 'End(HK)) :
  exact_coupling (cemetery_state d) (cemetery_state e) g ->
  state_le (marginal_right (restrict_live_pair g)) e.
Proof.
move => [_ [_ [wg [ml mr]]]] j.
have hi := restrict_right_formula j wg.
rewrite mr /cemetery_state /option_extend /= in hi.
rewrite - subv_ge0 hi addrK - psdlfE.
exact: ptrace_right_positive (wg.1 (None, Some j)).
Qed.
End MarginalRestriction.

Section MassRestriction.
Context {I J : countType} {H K : chsType}.
Local Notation HK := (@default_tchsType H K).
Lemma restrict_budget d e (g : option I * option J -> 'End(HK)) :
  state_wf d -> state_wf e ->
  exact_coupling (cemetery_state d) (cemetery_state e) g ->
  raw_mass d + raw_mass e <= 1 + raw_mass (restrict_live_pair g).
Proof.
move => wd we [_ [_ [wg [ml mr]]]].
have mg : raw_mass g = 1.
  by rewrite - (marginals_mass_statement wg).1 ml (cemetery_state_mass wd.2.1).
have sr := summable_curry wg.2.1.
have sc := summable_curry_swap wg.2.1.
have hml : Re (\Tr(marginal_left g None)) = raw_mass (fun j => g (None, j)).
  rewrite /marginal_left - (raw_trace_sum ((summable_curry (left_map_summable wg.1 wg.2.1)).1 None)).
  apply: congr1;
  apply: eq_sum => j;
  by rewrite /= trlf_ptrace2f.
have hmr : Re (\Tr(marginal_right g None)) = raw_mass (fun i => g (i, None)).
  rewrite /marginal_right - (raw_trace_sum ((summable_curry_swap (right_map_summable wg.1 wg.2.1)).1 None)).
  apply: congr1;
  apply: eq_sum => i;
  by rewrite /= trlf_ptrace1f.
have mleft := option_raw_massE (marginals_wf_statement wg).1.2.1.
have mright := option_raw_massE (marginals_wf_statement wg).2.2.1.
rewrite (marginals_mass_statement wg).1 hml mg in mleft.
rewrite (marginals_mass_statement wg).2 hmr mg in mright.
rewrite ml /cemetery_state /option_extend /= in mleft.
rewrite mr /cemetery_state /option_extend /= in mright.
have row := option_raw_massE (sr.1 None).
have col := option_raw_massE (sc.1 None).
have all := mass_pair_options wg.2.1.
rewrite mg in all.
have pe := trace_weight_nonnegative (wg.1(None, None)).
have de : raw_mass d = 1 - raw_mass (fun j => g (None, j)).
  by rewrite mleft addrAC subrr add0r.
have ee : raw_mass e = 1 - raw_mass (fun i => g (i, None)).
  by rewrite mright addrAC subrr add0r.
have E : raw_mass d + raw_mass e =
  1 + raw_mass (restrict_live_pair g) - Re (\Tr(g (None, None))).
  rewrite de ee row col all;
  ring.
rewrite E lerBlDr lerDl.
exact: pe.
Qed.
End MassRestriction.

Section RestrictionCoupling.
Context {I J : countType} {H K : chsType}.
Lemma cemetery_restrict_partial d e
  (g : option I * option J -> 'End(@default_tchsType H K)) :
  state_wf d -> state_wf e ->
  exact_coupling (cemetery_state d) (cemetery_state e) g ->
  partial_coupling 1 d e (restrict_live_pair g).
Proof.
move => wd we eg.
split;
  first exact: ler01.
split => //;
  split => //;
  split;
  first exact: restrict_live_pair_wf eg.2.2.1.
split;
  first exact: wd.2.2.
split;
  first exact: we.2.2.
split;
  first exact: cemetery_restrict_left eg.
split;
  first exact: cemetery_restrict_right eg.
exact: restrict_budget wd we eg.
Qed.
End RestrictionCoupling.

Section PrimalDefinitions.
Context {I J : countType} {H K : chsType}.
Local Notation HK := (@default_tchsType H K).
Definition cemetery_cost (Q : assertion (I * J)%type HK) :
  assertion (option I * option J)%type HK :=
  fun ij => match ij with (Some i, Some j) => Q (i, j)
  | _ => block_zero end.
Lemma cemetery_cost_admissible (Q : assertion (I * J)%type HK) :
  admissible Q -> admissible (cemetery_cost Q).
Proof.
move => [wf [m lb]].
have hm : Num.min m 0 <= m
  by rewrite /Num.min ge_min lexx.
have h0 : Num.min m 0 <= 0
  by rewrite /Num.min ge_min lexx orbT.
have wz : block_wf (@block_zero HK).
  by rewrite /block_wf /block_zero /block_embed /= hermlfE adjf0.
have bz : block_lower_bound (@block_zero HK) (Num.min m 0).
  rewrite /block_lower_bound /compressed /domain
  /finite_part /block_zero /block_embed /= comp_lfun0r comp_lfun0l.
  rewrite - [X in (_ <= X)](scale0r (\1 : 'End(HK))).
  apply: lev_wpscale2r;
  first by rewrite - psdlfE;
  exact: is_psdlf.
  change ((Num.min m 0)%:C <= (0 : R)%:C);
  by rewrite lecR.
split.
- move => [[i|] [j|]];
    rewrite /cemetery_cost /=;
    [exact: wf | exact: wz | exact: wz | exact: wz].
- exists (Num.min m 0);
    move => [[i|] [j|]];
    rewrite /cemetery_cost /=.
  + apply: (le_trans _ (lb (i, j))).
    apply: lev_wpscale2r;
      first by rewrite - psdlfE;
      exact: is_psdlf.
    by rewrite lecR.
  + exact: bz.
  + exact: bz.
  + exact: bz.
Qed.

Definition cemetery_joint (d : I -> 'End(H)) (e : J -> 'End(K))
  (g : I * J -> 'End(HK)) (ij : option I * option J) : 'End(HK) :=
  match ij with
  | (Some i, Some j) => g (i, j)
  | (Some i, None) => tensor_op
  (d i - marginal_left g i) (cemetery_density K : 'End(K))
  | (None, Some j) => tensor_op
  (cemetery_density H : 'End(H)) (e j - marginal_right g j)
  | (None, None) =>
  (1 - raw_mass d - raw_mass e + raw_mass g)%:C *:
  tensor_op (cemetery_density H : 'End(H)) (cemetery_density K : 'End(K))
  end.
Lemma cemetery_joint_live d e g :
  restrict_live_pair (cemetery_joint d e g) = g.
Proof.
by apply/funext;
  case.
Qed.
Lemma cemetery_joint_positive d e g :
  partial_coupling 1 d e g ->
  forall ij, cemetery_joint d e g ij \is psdlf.
Proof.
move => [b0 [wd [we [wg [bd [be [ml [mr budget]]]]]]]] [[i|] [j|]] /=.
- exact: wg.1.
- apply: tenf_psd;
    last exact: is_psdlf.
  by rewrite psdlfE subv_ge0;
    exact: ml.
- apply: tenf_psd;
    first exact: is_psdlf.
  by rewrite psdlfE subv_ge0;
    exact: mr.
- apply: psdlfZ;
    last by apply: tenf_psd;
    exact: is_psdlf.
  rewrite lecR.
  have he : 1 - raw_mass d - raw_mass e + raw_mass g =
      1 + raw_mass g - (raw_mass d + raw_mass e) by ring.
  by rewrite he subr_ge0.
Qed.
End PrimalDefinitions.

Section Completion.
Context {I J : countType} {H K : chsType}.
Local Notation HK := (@default_tchsType H K).
Lemma cemetery_joint_summable (d : I -> 'End(H)) (e : J -> 'End(K))
  (g : I * J -> 'End(HK)) :
  partial_coupling 1 d e g -> summable (cemetery_joint d e g).
Proof.
move => [_ [wd [we [wg rest]]]].
have sd := raw_difference_summable (marginals_wf_statement wg).1.2.1 wd.2.1.
have se := raw_difference_summable (marginals_wf_statement wg).2.2.1 we.2.1.
pose dl := fun i => d i - marginal_left g i.
pose er := fun j => e j - marginal_right g j.
have sl := product_summable (live_extend_summable sd)
  (sunit_summable_subproof (None : option J) (cemetery_density K : 'End(K))).
have sr := product_summable
  (sunit_summable_subproof (None : option I) (cemetery_density H : 'End(H)))
  (live_extend_summable se).
pose c := 1 - raw_mass d - raw_mass e + raw_mass g.
have sn := sunit_summable_subproof ((None, None) : option I * option J)
  (c%:C *: tensor_op (cemetery_density H : 'End(H)) (cemetery_density K : 'End(K))).
have he : cemetery_joint d e g =
  (Summable.build (extend_live_pair_summable wg.2.1) + Summable.build sl +
  Summable.build sr + Summable.build sn : {summable (option I * option J)%type -> 'End(HK)}).
  apply/funext;
  move => ij;
  case: ij => [oi oj];
  case: oi => [i|];
  case: oj => [j|];
  by rewrite !summableE /cemetery_joint /extend_live_pair /decode_live_pair
    /live_extend /sunit_def /= ?tenf0 ?ten0f ?add0r ?addr0.
by rewrite he;
  exact: summablefP.
Qed.
End Completion.

Section CompletionMarginals.
Context {I J : countType}{H K : chsType}.
Local Notation HK := (@default_tchsType H K).
Lemma cemetery_joint_left_some (d : I -> 'End(H))(e : J -> 'End(K))(g : I * J -> 'End(HK)) i :
  partial_coupling 1 d e g ->
  marginal_left (cemetery_joint d e g) (Some i) = d i.
Proof.
move => pg;
  have wg := pg.2.2.2.1.
have sj := cemetery_joint_summable pg;
  have pj := cemetery_joint_positive pg.
have sr := (summable_curry (left_map_summable pj sj)).1 (Some i).
rewrite /marginal_left (option_sumE sr).
change (trace_right (tensor_op (d i - marginal_left g i)
  (cemetery_density K : 'End(K))) + sum (fun j => trace_right (g (i, j))) = d i).
rewrite ptracef2_tens den1f_trlf scale1r.
change (d i - marginal_left g i + marginal_left g i = d i).
by rewrite subrK.
Qed.
Lemma cemetery_joint_right_some (d : I -> 'End(H))(e : J -> 'End(K))(g : I * J -> 'End(HK)) j :
  partial_coupling 1 d e g ->
  marginal_right (cemetery_joint d e g) (Some j) = e j.
Proof.
move => pg;
  have wg := pg.2.2.2.1.
have sj := cemetery_joint_summable pg;
  have pj := cemetery_joint_positive pg.
have sr := (summable_curry_swap (right_map_summable pj sj)).1 (Some j).
rewrite /marginal_right (option_sumE sr).
change (trace_left (tensor_op (cemetery_density H : 'End(H))
  (e j - marginal_right g j)) + sum (fun i => trace_left (g (i, j))) = e j).
rewrite ptracef1_tens den1f_trlf scale1r.
change (e j - marginal_right g j + marginal_right g j = e j).
by rewrite subrK.
Qed.
End CompletionMarginals.

Lemma sum_trace_scale {I : countType}{H K : chsType}(f : I -> 'End(H))(A : 'End(K)) :
  (forall i, f i \is psdlf) -> summable f ->
  sum (fun i => \Tr(f i) *: A) = (raw_mass f)%:C *: A.
Proof.
move => pf sf.
have lin : linear (fun c : C => c *: A) by move => a x y;
  rewrite scalerDl scalerA.
have st := trace_summable sf.
rewrite - (cvg_linearP_sum lin (summable_cvg (f := Summable.build st))).
by rewrite (raw_trace_complex pf sf).
Qed.

Section CompletionNone.
Context {I J : countType}{H K : chsType}.
Local Notation HK := (@default_tchsType H K).
Lemma cemetery_joint_left_none (d : I -> 'End(H))(e : J -> 'End(K))(g : I * J -> 'End(HK)) :
  partial_coupling 1 d e g ->
  marginal_left (cemetery_joint d e g) None =
  (1 - raw_mass d)%:C *: (cemetery_density H : 'End(H)).
Proof.
move => pg;
  have wg := pg.2.2.2.1.
have sj := cemetery_joint_summable pg;
  have pj := cemetery_joint_positive pg.
have sr := (summable_curry (left_map_summable pj sj)).1 None.
rewrite /marginal_left (option_sumE sr).
rewrite /cemetery_joint /= linearZ/= ptracef2_tens den1f_trlf scale1r.
under eq_sum do rewrite /cemetery_joint /= ptracef2_tens.
have pr j : e j - marginal_right g j \is psdlf
  by rewrite psdlfE subv_ge0;
  exact: pg.2.2.2.2.2.2.2.1.
have ss := raw_difference_summable (marginals_wf_statement wg).2.2.1 pg.2.2.1.2.1.
rewrite (sum_trace_scale _ pr ss)
  (raw_mass_difference (marginals_wf_statement wg).2.2.1 pg.2.2.1.2.1) (marginals_mass_statement wg).2.
rewrite - scalerDl - rmorphD;
  congr (_%:C *: _);
  ring.
Qed.
Lemma cemetery_joint_right_none (d : I -> 'End(H))(e : J -> 'End(K))(g : I * J -> 'End(HK)) :
  partial_coupling 1 d e g ->
  marginal_right (cemetery_joint d e g) None =
  (1 - raw_mass e)%:C *: (cemetery_density K : 'End(K)).
Proof.
move => pg;
  have wg := pg.2.2.2.1.
have sj := cemetery_joint_summable pg;
  have pj := cemetery_joint_positive pg.
have sr := (summable_curry_swap (right_map_summable pj sj)).1 None.
rewrite /marginal_right (option_sumE sr).
rewrite /cemetery_joint /= linearZ/= ptracef1_tens den1f_trlf scale1r.
under eq_sum do rewrite /cemetery_joint /= ptracef1_tens.
have pr i : d i - marginal_left g i \is psdlf
  by rewrite psdlfE subv_ge0;
  exact: pg.2.2.2.2.2.2.1.
have ss := raw_difference_summable (marginals_wf_statement wg).1.2.1 pg.2.1.2.1.
rewrite (sum_trace_scale _ pr ss)
  (raw_mass_difference (marginals_wf_statement wg).1.2.1 pg.2.1.2.1) (marginals_mass_statement wg).1.
rewrite - scalerDl - rmorphD;
  congr (_%:C *: _);
  ring.
Qed.
Lemma cemetery_joint_left (d : I -> 'End(H))(e : J -> 'End(K))(g : I * J -> 'End(HK)) :
  partial_coupling 1 d e g ->
  marginal_left (cemetery_joint d e g) = cemetery_state d.
Proof.
move => pg;
  apply/funext;
  case => [i|];
  first exact: cemetery_joint_left_some pg.
exact: cemetery_joint_left_none pg.
Qed.
Lemma cemetery_joint_right (d : I -> 'End(H))(e : J -> 'End(K))(g : I * J -> 'End(HK)) :
  partial_coupling 1 d e g ->
  marginal_right (cemetery_joint d e g) = cemetery_state e.
Proof.
move => pg;
  apply/funext;
  case => [j|];
  first exact: cemetery_joint_right_some pg.
exact: cemetery_joint_right_none pg.
Qed.
Lemma cemetery_joint_exact (d : I -> 'End(H))(e : J -> 'End(K))(g : I * J -> 'End(HK)) :
  partial_coupling 1 d e g ->
  exact_coupling (cemetery_state d) (cemetery_state e) (cemetery_joint d e g).
Proof.
move => pg;
  have wd := pg.2.1;
  have we := pg.2.2.1.
have nl := cemetery_state_normalized wd;
  have nr := cemetery_state_normalized we.
have sj := cemetery_joint_summable pg;
  have pj := cemetery_joint_positive pg.
have ml := cemetery_joint_left pg;
  have mr := cemetery_joint_right pg.
split;
  first exact: nl.1.
split;
  first exact: nr.1.
split;
  last by split.
split => //;
  split => //.
rewrite - (left_marginal_mass pj sj) ml nl.2;
  exact: lexx.
Qed.
End CompletionNone.

(* CemeteryExpectation *)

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

Lemma positive_esum_option {I : countType} (f : option I -> \bar R) :
  (forall o, (0 <= f o)%E) ->
  positive_esum f = (f None + positive_esum (fun i => f (Some i)))%E.
Proof.
move => fn;
  rewrite (positive_esum_esum fn) (positive_esum_esum (fun i => fn (Some i))).
rewrite (@esumID R [the choiceType of option I] [set None] setT f (fun o _ => fn o)).
rewrite setTI esum_set1.
congr (_ + _)%E.
apply: reindex_esum.
split.
- by move => i _;
    split => // /eqP.
- by move => i j _ _ [].
- move => [i|] /= [_ h];
    first by exists i.
  by exfalso;
    apply: h.
Qed.

Lemma positive_esum_pair_options {I J : countType}
  (f : option I * option J -> \bar R) :
  (forall ij, (0 <= f ij)%E) -> positive_esum f =
  (f (None, None) + positive_esum (fun j => f (None, Some j)) +
  positive_esum (fun i => f (Some i, None)) +
  positive_esum (fun ij : I * J => f (Some ij.1, Some ij.2)))%E.
Proof.
move => fn.
transitivity (positive_esum (fun ij : option I * option J => f (ij.1, ij.2)));
  first by apply: positive_esum_ext;
  case.
rewrite (@positive_esum_pair [the countType of option I]
  [the countType of option J] (fun i j => f (i, j)) (fun i j => fn (i, j))).
rewrite (positive_esum_option (fun i => positive_esum_ge0 (fun j => f (i, j)))).
rewrite (positive_esum_option (fun j => fn (None, j))).
have step i : positive_esum (fun j => f (Some i, j)) =
    (f (Some i, None) + positive_esum (fun j => f (Some i, Some j)))%E
  by exact: positive_esum_option.
rewrite (positive_esum_ext step) (positive_esum_add
  (fun i => fn (Some i, None))
  (fun i => positive_esum_ge0 (fun j => f (Some i, Some j)))).
rewrite - (@positive_esum_pair I J (fun i j => f (Some i, Some j))
  (fun i j => fn (Some i, Some j))).
by rewrite addeA.
Qed.

Lemma positive_esum_trace_scale {I : countType} {H : chsType}
  (g : I -> 'End(H)) (c : R) :
  (forall i, g i \is psdlf) -> summable g -> 0 <= c ->
  positive_esum (fun i => (c * Re (\Tr (g i)))%:E) =
  (c * raw_mass g)%:E.
Proof.
move => pg sg c0.
have h := @positive_esum_weighted I (fun _ => 0%E)
  (fun i => Re (\Tr (g i))) c (fun _ => lexx 0%E)
  (fun i => trace_weight_nonnegative (pg i)) (trace_weights_summable sg) c0.
rewrite positive_esum0 add0e (trace_weights_mass sg) in h.
have he : (fun j : I => (0%E + (c * Re (\Tr (g j)))%:E)%E) =
    (fun j : I => (c * Re (\Tr (g j)))%:E)
  by apply/funext => j;
  rewrite add0e.
by rewrite he in h.
Qed.

Lemma cemetery_expect {I J : countType} {H K : chsType}
  (Q : assertion (I * J)%type (@default_tchsType H K))
  (g : option I * option J -> 'End(@default_tchsType H K)) :
  admissible Q -> state_wf g ->
  expect (cemetery_cost Q) g =
  expect Q (restrict_live_pair g).
Proof.
move => aq wg.
pose m := Num.min (chosen_lower_bound Q) 0.
have mm : m <= chosen_lower_bound Q
  by rewrite /m /Num.min ge_min lexx.
have m0 : m <= 0
  by rewrite /m /Num.min ge_min lexx orbT.
have lq : lower_bound Q m := lower_bound_weaken mm (chosen_lower_boundP aq).
have lz : block_lower_bound (@block_zero (@default_tchsType H K)) m.
  rewrite /block_lower_bound /compressed /domain
    /finite_part /block_zero /block_embed /=
    comp_lfun0r comp_lfun0l.
  rewrite - [X in (_ <= X)](scale0r (\1 : 'End(@default_tchsType H K))).
  apply: lev_wpscale2r;
  first by rewrite - psdlfE;
  exact: is_psdlf.
  change (m%:C <= (0 : R)%:C);
  by rewrite lecR.
have lc : lower_bound (cemetery_cost Q) m.
  by move => [[i|][j|]];
  rewrite /cemetery_cost /=;
    [exact: lq | exact: lz | exact: lz | exact: lz].
have wl := restrict_live_pair_wf wg.
rewrite (expect_reference (cemetery_cost_admissible aq) wg lc)
  (expect_reference aq wl lq) /expect_with.
rewrite (positive_esum_pair_options
  (fun ij => block_shift_expect_nonnegative (lc ij) (wg.1 ij))).
have hz (rho : 'End(@default_tchsType H K)) :
    block_expect (block_shift ( - m) block_zero) rho =
    (( - m) * Re (\Tr rho))%:E.
  by rewrite block_shift_expect /block_zero /block_embed
    /block_expect /domain /finite_part /=
    comp_lfun1l comp_lfun1r eqxx comp_lfun0l linear0 add0e.
have sr := option_restrict_summable ((summable_curry wg.2.1).1 None).
have sc := option_restrict_summable ((summable_curry_swap wg.2.1).1 None).
have nm : 0 <= - m by rewrite oppr_ge0.
rewrite /cemetery_cost /= hz.
have hr := positive_esum_ext (fun j : J => hz (g (None, Some j))).
have hc := positive_esum_ext (fun i : I => hz (g (Some i, None))).
rewrite hr hc
  (positive_esum_trace_scale (fun j => wg.1 (None, Some j)) sr nm)
  (positive_esum_trace_scale (fun i => wg.1 (Some i, None)) sc nm).
rewrite !addeA - !EFinD.
have coeff : m * raw_mass g +
    - m * Re (\Tr (g (None, None))) +
    - m * raw_mass (fun j => g (None, Some j)) +
    - m * raw_mass (fun i => g (Some i, None)) =
    m * raw_mass (restrict_live_pair g).
  rewrite (mass_pair_options wg.2.1);
  ring.
rewrite coeff.
have hl : (fun ij : I * J => block_expect
    (block_shift ( - m) (Q (ij.1, ij.2))) (g (Some ij.1, Some ij.2))) =
    (fun ij : I * J => block_expect
    (block_shift ( - m) (Q ij)) (restrict_live_pair g ij))
  by apply/funext;
  case.
apply: f_equal;
  apply: f_equal;
  exact: hl.
Qed.

(* SplitPairing *)

Section Split.
Context {I J : countType} {H K : chsType}.
Let HK := @default_tchsType H K.
Definition raw_split (A : I -> 'End(H)) (B : J -> 'End(K)) : I * J -> 'End(HK) :=
  fun st => tensor_op (A st.1) (\1 : 'End(K)) + tensor_op (\1 : 'End(H)) (B st.2).
Lemma tensor_left_mono (X Y : 'End(H)) : X ⊑ Y ->
  (tensor_op X (\1 : 'End(K))) ⊑ tensor_op Y (\1 : 'End(K)).
Proof.
move => xy;
  rewrite - subv_ge0 - tenfBl.
apply: tenf_ge0;
  first by rewrite subv_ge0.
by rewrite - psdlfE;
  exact: is_psdlf.
Qed.
Lemma tensor_right_mono (X Y : 'End(K)) : X ⊑ Y ->
  (tensor_op (\1 : 'End(H)) X) ⊑ tensor_op (\1 : 'End(H)) Y.
Proof.
move => xy;
  rewrite - subv_ge0 - tenfBr.
apply: tenf_ge0;
  last by rewrite subv_ge0.
by rewrite - psdlfE;
  exact: is_psdlf.
Qed.
Lemma split_bounded (A : I -> 'End(H)) (B : J -> 'End(K)) :
  bounded (embed A) ->
  bounded (embed B) ->
  bounded (embed (raw_split A B)).
Proof.
move => [ha [M [M0 mb]]] [hb [N [N0 nb]]].
split.
- move => [i j];
    split;
    last by [].
  apply: hermlfD.
  + apply: tenf_herm;
      [exact: (ha i).1 | exact: is_hermlf].
  + apply: tenf_herm;
      [exact: is_hermlf | exact: (hb j).1].
- exists (M + N);
    split;
    first exact: addr_ge0.
  move => [i j];
    split.
  + have t := levD (tensor_left_mono (mb i).1) (tensor_right_mono (nb j).1).
    move: t;
      rewrite tenfZl tenfZr !tenf11 - scalerDl - opprD.

    by rewrite rmorphD /raw_split /=.
  + have t := levD (tensor_left_mono (mb i).2) (tensor_right_mono (nb j).2).
    move: t;
      rewrite tenfZl tenfZr !tenf11 - scalerDl.

    by rewrite rmorphD /raw_split /=.
Qed.
Lemma bounded_reindex {L : countType} (f : L -> I) (A : I -> 'End(H)) :
  bounded (embed A) ->
  bounded (embed (fun i => A (f i))).
Proof.
move => [ha [M [M0 mb]]];
  split;
  first by move => i;
  exact: ha.
by exists M;
  split => // i;
  exact: mb.
Qed.
Lemma left_pair (A : 'End(H)) (X : 'End(HK)) :
  \Tr (tensor_op A (\1 : 'End(K)) \o X) = \Tr (A \o trace_right X).
Proof.
by rewrite - (@ptracef2_comp1l H H H K HK HK HK X A) - trlf_ptrace2f.
Qed.
Lemma right_pair (B : 'End(K)) (X : 'End(HK)) :
  \Tr (tensor_op (\1 : 'End(H)) B \o X) = \Tr (B \o trace_left X).
Proof.
by rewrite - (@ptracef1_comp1l H K K K HK HK HK X B) - trlf_ptrace1f.
Qed.
Lemma tensor_left_bounded (A : I -> 'End(H)) :
  bounded (embed A) ->
  bounded (embed (fun ij : I * J => tensor_op (A ij.1) (\1 : 'End(K)))).
Proof.
move => [ha [M [M0 mb]]];
  split.
- move => [i j];
    split;
    last by [].
  apply: tenf_herm;
    [exact: (ha i).1 | exact: is_hermlf].
- exists M;
    split => // [[i j]];
    split.
  + move: (tensor_left_mono (mb i).1);
      by rewrite tenfZl tenf11.
  + move: (tensor_left_mono (mb i).2);
      by rewrite tenfZl tenf11.
Qed.
Lemma tensor_right_bounded (B : J -> 'End(K)) :
  bounded (embed B) ->
  bounded (embed (fun ij : I * J => tensor_op (\1 : 'End(H)) (B ij.2))).
Proof.
move => [hb [N [N0 nb]]];
  split.
- move => [i j];
    split;
    last by [].
  apply: tenf_herm;
    [exact: is_hermlf | exact: (hb j).1].
- exists N;
    split => // [[i j]];
    split.
  + move: (tensor_right_mono (nb j).1);
      by rewrite tenfZr tenf11.
  + move: (tensor_right_mono (nb j).2);
      by rewrite tenfZr tenf11.
Qed.
Lemma left_trace_pairing (A : I -> 'End(H)) (g : I * J -> 'End(HK)) :
  bounded (embed A) -> state_wf g ->
  sum (fun ij : I * J => \Tr (tensor_op (A ij.1) (\1 : 'End(K)) \o g ij)) =
  sum (fun i => \Tr (A i \o marginal_left g i)).
Proof.
move => ba wg.
have sf := bounded_trace_summable (tensor_left_bounded ba) wg.1 wg.2.1.
rewrite (sum_curry sf);
  apply: eq_sum => i.
transitivity (sum (fun j => \Tr (A i \o trace_right (g (i, j))))).
- by apply: eq_sum => j;
    exact: left_pair.
- symmetry;
    apply: (cvg_linearP_sum (f := fun X : 'End(H) => \Tr (A i \o X))).
  + by move => a x y;
      rewrite linearPr/= linearP.
  + apply: norm_bounded_cvg;
      exact: ((summable_curry (left_map_summable wg.1 wg.2.1)).1 i).
Qed.
Lemma right_trace_pairing (B : J -> 'End(K)) (g : I * J -> 'End(HK)) :
  bounded (embed B) -> state_wf g ->
  sum (fun ij : I * J => \Tr (tensor_op (\1 : 'End(H)) (B ij.2) \o g ij)) =
  sum (fun j => \Tr (B j \o marginal_right g j)).
Proof.
move => bb wg.
have sf := bounded_trace_summable (tensor_right_bounded bb) wg.1 wg.2.1.
rewrite (sum_curry_swap sf);
  apply: eq_sum => j.
transitivity (sum (fun i => \Tr (B j \o trace_left (g (i, j))))).
- by apply: eq_sum => i;
    exact: right_pair.
- symmetry;
    apply: (cvg_linearP_sum (f := fun X : 'End(K) => \Tr (B j \o X))).
  + by move => a x y;
      rewrite linearPr/= linearP.
  + apply: norm_bounded_cvg;
      exact: ((summable_curry_swap (right_map_summable wg.1 wg.2.1)).1 j).
Qed.
Lemma split_trace_pairing (A : I -> 'End(H)) (B : J -> 'End(K)) (g : I * J -> 'End(HK)) :
  bounded (embed A) -> bounded (embed B) -> state_wf g ->
  sum (fun ij : I * J => \Tr (raw_split A B ij \o g ij)) =
  sum (fun i => \Tr (A i \o marginal_left g i)) + sum (fun j => \Tr (B j \o marginal_right g j)).
Proof.
move => ba bb wg.
have sl := bounded_trace_summable (tensor_left_bounded ba) wg.1 wg.2.1.
have sr := bounded_trace_summable (tensor_right_bounded bb) wg.1 wg.2.1.
transitivity (sum (Summable.build sl + Summable.build sr)).
- apply: eq_sum => [[i j]];
    by rewrite /raw_split linearDl linearD.
- by rewrite summable_sumD (left_trace_pairing ba wg) (right_trace_pairing bb wg).
Qed.
End Split.

(* StateNormalization *)

Section Scale.
Context {I : countType} {H : chsType}.
Lemma mass_zero_state : mass (fun _ : I => (0 : 'End(H))) = 0.
Proof.
rewrite /raw_mass.
under eq_sum do rewrite linear0.
by rewrite summable_sum_cst0 /=.
Qed.
Lemma expect_zero_state (P : assertion I H) :
  expect P (fun => 0) = 0%E.
Proof.
rewrite /expect /expect_with mass_zero_state mulr0 add0e.
transitivity (positive_esum (fun _ : I => 0%E));
  last exact: positive_esum0.
apply: positive_esum_ext => i;
  exact: block_zero_trace_statement.
Qed.
Lemma scale_state_wf (a : R) (d : I -> 'End(H)) :
  0 <= a -> state_wf d -> a * mass d <= 1 ->
  state_wf (scale_state a d).
Proof.
move => a0 wd mass;
  split.
- by move => i;
    rewrite /scale_state;
    apply: psdlfZ;
    [rewrite ler0c|exact: wd.1].
- split;
    first exact: summable_funZ _ wd.2.1.
  by rewrite /scale_state (raw_mass_scale a0 wd.1 wd.2.1).
Qed.
Lemma scale_state_mass (a : R) (d : I -> 'End(H)) :
  0 <= a -> state_wf d ->
  mass (scale_state a d) = a * mass d.
Proof.
move => a0 wd;
  exact: raw_mass_scale a0 wd.1 wd.2.1.
Qed.
Lemma block_expect_state_scale (a : R) (A : block H) (rho : 'End(H)) :
  0 <= a ->
  block_expect A (a%:C *: rho) = (a%:E * block_expect A rho)%E.
Proof.
move => a0;
  case: (eqVneq a 0) => [ -> |anz].
- by rewrite rmorph0 scale0r block_zero_trace_statement mul0e.
- have canz : (a%:C : C) != 0 by rewrite eq_complex /= eqxx andbT.
  have dom : (domain A \o (a%:C *: rho) \o domain A == a%:C *: rho) =
    (domain A \o rho \o domain A == rho).
    by rewrite - comp_lfunZr - comp_lfunZl (inj_eq (scalerI canz)).
  rewrite /block_expect dom;
    case: ifP => d.
  + rewrite - comp_lfunZr linearZ/= - EFinM;
      congr EFin.
    by case: (\Tr (finite_part A \o rho)) => x y /=;
      rewrite mul0r subr0.
  + have ap : 0 < a by rewrite lt_neqAle eq_sym anz a0.
    by rewrite /mule/= eqe (negbTE anz) lte_fin ap.
Qed.
Lemma expect_state_scale (a : R) (P : assertion I H) (g : I -> 'End(H)) :
  0 <= a -> admissible P -> state_wf g ->
  expect P (scale_state a g) =
  (a%:E * expect P g)%E.
Proof.
move => a0 ap wg;
  rewrite /expect /expect_with /scale_state
  (raw_mass_scale a0 wg.1 wg.2.1).
have et i : block_expect (block_shift ( - chosen_lower_bound P) (P i)) (a%:C *: g i) =
  (a%:E * block_expect (block_shift ( - chosen_lower_bound P) (P i)) (g i))%E.
  exact: block_expect_state_scale a0.
have nn i := block_shift_expect_nonnegative (chosen_lower_boundP ap i) (wg.1 i).
rewrite (positive_esum_ext et) (positive_esum_scale nn a0).
have de : ((chosen_lower_bound P * mass g)%:E +?
  positive_esum (fun i => block_expect
  (block_shift ( - chosen_lower_bound P) (P i)) (g i)))%E.
  exact: fin_num_adde_defr.
rewrite (muleDr _ de)// - EFinM;
  congr (_ + _)%E;
  congr EFin;
  ring.
Qed.
Lemma normalize_state (g : I -> 'End(H)) :
  state_wf g -> 0 < mass g ->
  normalized (scale_state ((mass g)^-1)%R g).
Proof.
move => wg mp;
  have inv0 : 0 <= ((mass g)^-1)%R by rewrite invr_ge0;
  exact: ltW mp.
have mnz : mass g != 0 by rewrite gt_eqF.
have me : ((mass g)^-1)%R * mass g = 1 by rewrite mulVf.
split;
  first by apply: scale_state_wf => //;
  rewrite me.
by rewrite scale_state_mass// me.
Qed.
End Scale.

Section MarginalScale.
Context {I J : countType} {H K : chsType}.
Lemma marginals_zero :
  marginal_left (fun _ : I * J => (0 : 'End(@default_tchsType H K))) = (fun => 0) /\
  marginal_right (fun _ : I * J => (0 : 'End(@default_tchsType H K))) = (fun => 0).
Proof.
split;
  apply/funext => i;
  rewrite /marginal_left /marginal_right.
all : under eq_sum do rewrite linear0.
all : exact: summable_sum_cst0.
Qed.
Lemma marginals_scale (a : R) (g : I * J -> 'End(@default_tchsType H K)) :
  state_wf g ->
  marginal_left (scale_state a g) = scale_state a (marginal_left g) /\
  marginal_right (scale_state a g) = scale_state a (marginal_right g).
Proof.
move => wg;
  split;
  apply/funext => i.
- rewrite /marginal_left /scale_state.
  under eq_sum do rewrite linearZ/=.
  exact: (raw_sumZ _ ((summable_curry (left_map_summable wg.1 wg.2.1)).1 i)).
- rewrite /marginal_right /scale_state.
  under eq_sum do rewrite linearZ/=.
  exact: (raw_sumZ _ ((summable_curry_swap (right_map_summable wg.1 wg.2.1)).1 i)).
Qed.
Lemma exact_coupling_scale (a : R) (d : I -> 'End(H)) (e : J -> 'End(K))
  (g : I * J -> 'End(@default_tchsType H K)) :
  0 <= a -> a <= 1 -> exact_coupling d e g ->
  exact_coupling (scale_state a d) (scale_state a e)
  (scale_state a g).
Proof.
move => a0 a1 [wd [we [wg [ml mr]]]].
have wscale (T : countType) (V : chsType) (f : T -> 'End(V)) (wf : state_wf f) :
  state_wf (scale_state a f).
  apply: scale_state_wf => //.
  apply: (le_trans (ler_wpM2l a0 wf.2.2));
  by rewrite mulr1.
split;
  first exact: wscale wd.
split;
  first exact: wscale we.
split;
  first exact: wscale wg.
have [l r] := marginals_scale a wg.
by split;
  rewrite ?l ?r ?ml ?mr.
Qed.
End MarginalScale.

(* CouplingTransport *)

Section ClosedFeasible.
Context {I J : countType} {H K : chsType}.
Let HK := @default_tchsType H K.
Let l1joint := {summable (I * J)%type -> 'End(HK)}.

Lemma closed_left_equality (d : I -> 'End(H)) : summable d ->
  closed [set g : l1joint | marginal_left g = d].
Proof.
move => sd.
have eqset : [set g : l1joint | marginal_left g = d] =
  left_summable @^-1` [set (Summable.build sd)].
  rewrite predeqE => g;
  split => h.
- apply/summableP => i;
    by rewrite left_summableE /= h.
- apply/funext => i;
    have hi := congr1 (fun x : {summable I -> 'End(H)} => x i) h.
    by move: hi;
    rewrite left_summableE /=.
  rewrite eqset;
    apply: closed_comp => [g _|].
- exact: left_summable_continuous.
- apply: closed1;
    exact: norm_hausdorff.
Qed.

Lemma closed_right_equality (e : J -> 'End(K)) : summable e ->
  closed [set g : l1joint | marginal_right g = e].
Proof.
move => se.
have eqset : [set g : l1joint | marginal_right g = e] =
  right_summable @^-1` [set (Summable.build se)].
  rewrite predeqE => g;
  split => h.
- apply/summableP => j;
    by rewrite right_summableE /= h.
- apply/funext => j;
    have hj := congr1 (fun x : {summable J -> 'End(K)} => x j) h.
    by move: hj;
    rewrite right_summableE /=.
  rewrite eqset;
    apply: closed_comp => [g _|].
- exact: right_summable_continuous.
- apply: closed1;
    exact: norm_hausdorff.
Qed.

Lemma closed_raw_mass_lower (a : R) :
  closed [set g : l1joint | a <= raw_mass g].
Proof.
change (closed ((fun g : l1joint => raw_mass g) @^-1`
  [set x : R | a <= x])).
apply: closed_comp.
- move => g _;
    apply: raw_mass_continuous.
- exact: closed_ge.
Qed.

Lemma compact_dominated_l1 (d : I -> 'End(H)) (e : J -> 'End(K)) :
  state_wf d -> state_wf e ->
  compact [set g : l1joint | finite_dominated d e g].
Proof.
move => wd we.
apply: (@compact_l1 [the choiceType of (I * J)%type]
  [the completeNormedModType C of 'End(HK)]
  [set g : {ptws (I * J)%type -> 'End(HK)} | finite_dominated d e g]).
- move => g fg;
    exact: (@finite_dominated_wf I J H K d e wd g fg).2.1.
- exact: finite_dominated_uniform_tail wd we.
- exact: compact_finite_dominated wd.
Qed.

Lemma exact_feasible_set (d : I -> 'End(H)) (e : J -> 'End(K)) :
  state_wf d -> state_wf e ->
  [set g : l1joint | exact_coupling d e g] =
  [set g : l1joint | finite_dominated d e g] `&`
  ([set g : l1joint | marginal_left g = d] `&`
  [set g : l1joint | marginal_right g = e]).
Proof.
move => wd we;
  rewrite predeqE => g;
  split.
- move => [_ [_ [wg [ld rd]]]].
  split;
    last by split.
  apply: marginals_finite_dominated => //.
  + by move => i;
      rewrite ld.
  + by move => j;
      rewrite rd.
- move => [fg [ld rd]].
  split => //;
    split => //;
    split;
    last by split.
  exact: (@finite_dominated_wf I J H K d e wd g fg).
Qed.

Lemma compact_exact_feasible (d : I -> 'End(H)) (e : J -> 'End(K)) :
  state_wf d -> state_wf e ->
  compact [set g : l1joint | exact_coupling d e g].
Proof.
move => wd we;
  rewrite exact_feasible_set//.
apply: compact_closedI;
  first exact: compact_dominated_l1 wd we.
apply: closedI;
  [exact: closed_left_equality wd.2.1|exact: closed_right_equality we.2.1].
Qed.

Lemma partial_feasible_set (d : I -> 'End(H)) (e : J -> 'End(K)) :
  state_wf d -> state_wf e ->
  [set g : l1joint | partial_coupling 1 d e g] =
  [set g : l1joint | finite_dominated d e g] `&`
  [set g : l1joint | raw_mass d + raw_mass e - 1 <=
  raw_mass g].
Proof.
move => wd we;
  rewrite predeqE => g;
  split.
- move => [_ [_ [_ [wg [_ [_ [ld [rd mass]]]]]]]].
  split;
    first exact: marginals_finite_dominated wg ld rd.
  by rewrite /= lerBlDr (addrC (raw_mass g) 1);
    exact: mass.
- move => [fg mass].
  have wg := @finite_dominated_wf I J H K d e wd g fg.
  have [ld rd] := @finite_dominated_marginals I J H K d e wd g fg.
  split;
    first exact: ler01.
  split => //;
    split => //;
    split => //.
  split;
    first exact: wd.2.2.
  split;
    first exact: we.2.2.
  split => //;
    split => //.
  by move: mass;
    rewrite /= lerBlDr (addrC (raw_mass g) 1).
Qed.

Lemma compact_partial_feasible (d : I -> 'End(H)) (e : J -> 'End(K)) :
  state_wf d -> state_wf e ->
  compact [set g : l1joint | partial_coupling 1 d e g].
Proof.
move => wd we;
  rewrite partial_feasible_set//.
apply: compact_closedI;
  first exact: compact_dominated_l1 wd we.
exact: closed_raw_mass_lower.
Qed.

Lemma exact_couplings_compact_statement  :
  (forall d e,
  state_wf d -> state_wf e -> compact [set g : {summable (I * J)%type -> 'End(tensor_space H K)} | (@exact_coupling I J H K) d e g])%R.
Proof. exact: compact_exact_feasible. Qed.

Lemma partial_couplings_compact_statement  :
  (forall d e,
  state_wf d -> state_wf e -> compact [set g : {summable (I * J)%type -> 'End(tensor_space H K)} | (@partial_coupling I J H K) 1 d e g])%R.
Proof. exact: compact_partial_feasible. Qed.

Lemma exact_cost_image (Q : assertion (I * J)%type HK)
  (d : I -> 'End(H)) (e : J -> 'End(K)) :
  (fun g : l1joint => expect Q g) @`
  [set g : l1joint | exact_coupling d e g] =
  [set v | exists g, exact_coupling d e g /\ v = expect Q g].
Proof.
rewrite predeqE => v;
  split.
- move => [g eg <- ];
    by exists g.
- move => [g [eg -> ]].
  have sg := eg.2.2.1.2.1.
  exists (Summable.build sg);
    first exact: eg.
  reflexivity.
Qed.

Lemma partial_cost_image (Q : assertion (I * J)%type HK)
  (d : I -> 'End(H)) (e : J -> 'End(K)) :
  (fun g : l1joint => expect Q g) @`
  [set g : l1joint | partial_coupling 1 d e g] =
  [set v | exists g, partial_coupling 1 d e g /\ v = expect Q g].
Proof.
rewrite predeqE => v;
  split.
- move => [g eg <- ];
    by exists g.
- move => [g [eg -> ]].
  have sg := eg.2.2.2.1.2.1.
  exists (Summable.build sg);
    first exact: eg.
  reflexivity.
Qed.

Lemma transport_attained_statement  :
  (forall Q d e,
  admissible Q -> state_wf d -> state_wf e -> mass d = mass e ->
  exists g, (@exact_coupling I J H K) d e g /\ expect Q g = (@transport I J H K) Q d e)%R.
Proof.
move => Q d e admissibleQ wd we meq.
have nonempty : [set g : l1joint | exact_coupling d e g] !=set0.
  have eg := product_coupling_statement wd we meq.
  exists (Summable.build eg.2.2.1.2.1);
  exact: eg.
have [g [eg opt]] := compact_closed_sublevels_minimum nonempty
  (compact_exact_feasible wd we) (fun a => @expectation_sublevel_closed
    [the countType of (I * J)%type] HK Q a).
exists g;
  split => //.
by rewrite /transport - exact_cost_image.
Qed.

Lemma partial_transport_attained_statement  :
  (forall Q d e,
  admissible Q -> state_wf d -> state_wf e ->
  exists g, (@partial_coupling I J H K) 1 d e g /\
    expect Q g = (@partial_transport I J H K) Q 1 d e)%R.
Proof.
move => Q d e admissibleQ wd we.
have nonempty : [set g : l1joint | partial_coupling 1 d e g] !=set0.
  have [g eg] := partial_exists_statement wd we.
  exists (Summable.build eg.2.2.2.1.2.1);
  exact: eg.
have [g [eg opt]] := compact_closed_sublevels_minimum nonempty
  (compact_partial_feasible wd we) (fun a => @expectation_sublevel_closed
    [the countType of (I * J)%type] HK Q a).
exists g;
  split => //.
by rewrite /partial_transport - partial_cost_image.
Qed.

End ClosedFeasible.

(* AdmissiblePartialMath *)

(* Compactness applies to every extended-block expectation sublevel.  The
   source admissibility premise is retained exactly; no nonnegativity is
   needed for this existence theorem. *)
Lemma admissible_partial_attained {I J : countType} {H K : chsType}
  (Q : assertion (I * J)%type (@default_tchsType H K))
  (d : I -> 'End(H)) (e : J -> 'End(K)) :
  admissible Q -> state_wf d -> state_wf e ->
  exists out, partial_coupling 1 d e out /\
  expect Q out = partial_transport Q 1 d e.
Proof.
move => admissibleQ wd we.
have nonempty : [set g : {summable (I * J)%type -> 'End(@default_tchsType H K)} |
    partial_coupling 1 d e g] !=set0.
  have [g eg] := partial_exists_statement wd we.
  exists (Summable.build eg.2.2.2.1.2.1);
  exact: eg.
have [g [eg opt]] := compact_closed_sublevels_minimum nonempty
  (compact_partial_feasible wd we) (fun a => @expectation_sublevel_closed
    [the countType of (I * J)%type] (@default_tchsType H K) Q a).
exists g;
  split => //.
by rewrite /partial_transport - partial_cost_image.
Qed.

(* CemeteryTransport *)

Section PrimalValue.
Context {I J : countType} {H K : chsType}.
Local Notation HK := (@default_tchsType H K).
Lemma cemetery_transport (Q : assertion (I * J)%type HK)
  (d : I -> 'End(H)) (e : J -> 'End(K)) :
  admissible Q -> state_wf d -> state_wf e ->
  partial_transport Q 1 d e =
  transport (cemetery_cost Q) (cemetery_state d) (cemetery_state e).
Proof.
move => aq wd we.
apply/eqP;
  rewrite eq_le;
  apply/andP;
  split.
- apply/ereal_infP => v [g [eg -> ]].
  have pg := cemetery_restrict_partial wd we eg.
  rewrite (cemetery_expect aq eg.2.2.1).
  apply: ereal_inf_lbound;
    exists (restrict_live_pair g);
    by split.
- apply/ereal_infP => v [g [pg -> ]].
  have eg := cemetery_joint_exact pg.
  apply: ereal_inf_lbound.
  exists (cemetery_joint d e g);
    split;
    first exact: eg.
  by rewrite (cemetery_expect aq eg.2.2.1) cemetery_joint_live.
Qed.
End PrimalValue.

(* CompactMonotone *)

Section General.
Context {T : ptopologicalType}.
Variable (A : set T) (f : nat -> T -> \bar R).
Lemma compact_monotone_minimax : A !=set0 -> compact A ->
  (forall n a, closed [set x | (f n x <= a)%E]) ->
  (forall n m, (n <= m)%N -> forall x, A x -> (f n x <= f m x)%E) ->
  ereal_inf ((fun x => ereal_sup [set v | exists n, v = f n x]) @` A) =
  ereal_sup [set v | exists n, v = ereal_inf (f n @` A)].
Proof.
move => ne cA cf mf.
pose a := ereal_sup [set v | exists n, v = ereal_inf (f n @` A)].
have nonempty n : exists x, A x /\ (f n x <= a)%E.
  have [x [Ax fx]] := compact_closed_sublevels_minimum ne cA (cf n).
  exists x;
  split => //;
  rewrite fx;
  apply: ereal_sup_ubound;
  by exists n.
have fam : closed_fam_of A [set : nat] (fun n => A `&` [set x | (f n x <= a)%E]).
  by exists (fun n => [set x | (f n x <= a)%E]) => // n _;
  exact: cf.
have fi : finI [set : nat] (fun n => A `&` [set x | (f n x <= a)%E]).
  move => D _;
  pose N := (\max_(n <- D) n)%N.
  have [x [Ax fx]] := nonempty N.
  exists x => n nD;
  split => //.
  apply: (le_trans (mf _ _ _ _ Ax) fx).
  exact: (leq_bigmax_seq n nD (erefl true)).
have [x hx] : (\bigcap_(n in [set : nat]) (A `&` [set x | (f n x <= a)%E])) !=set0.
  move: cA;
  rewrite compact_In0 => cA;
  exact: cA _ _ _ fam fi.
have Ax : A x := (hx 0%N I).1.
apply/eqP;
  rewrite eq_le;
  apply/andP;
  split.
- apply: (le_trans (ereal_inf_lbound _)).
  + by exists x.
  + apply/ereal_supP => v [n -> ];
      exact: (hx n I).2.
- apply/ereal_infP => v [y Ay <- ].
  apply/ereal_supP => z [n -> ].
  apply: (le_trans (ereal_inf_lbound _)).
  + by exists y.
  + apply: ereal_sup_ubound;
      by exists n.
Qed.
End General.

(* TransportApproximation *)

Section Transport.
Context {I J : countType} {H K : chsType}.
Local Notation HK := (@default_tchsType H K).
Local Notation l1joint := {summable (I * J)%type -> 'End(HK)}.
Lemma transport_bounded_approximation
  (P : assertion (I * J)%type HK)
  (A : nat -> assertion (I * J)%type HK)
  (d : I -> 'End(H)) (e : J -> 'End(K)) :
  state_wf d -> state_wf e ->
  raw_mass d = raw_mass e ->
  bounded_approximation P A ->
  transport P d e =
  ereal_sup [set v | exists n, v = transport (A n) d e].
Proof.
move => wd we meq [ba [lb eqP]].
pose S := [set g : l1joint | exact_coupling d e g].
have ne : S !=set0.
  have ep := product_coupling_statement wd we meq.
  exists (Summable.build ep.2.2.1.2.1);
  exact: ep.
have cS : compact S := compact_exact_feasible wd we.
have closedf n a : closed [set g : l1joint | (expect (A n) g <= a)%E].
  exact: expectation_sublevel_closed.
have mf n m : (n <= m)%N -> forall g : l1joint, S g ->
  (expect (A n) g <= expect (A m) g)%E.
  move => nm g eg.
  have step i : (expect (A i) g <= expect (A i.+1) g)%E.
    exact: expect_mono_statement (admissible_bounded_statement (ba i).1)
      (admissible_bounded_statement (ba i.+1).1) eg.2.2.1 (ba i).2.1.
  exact: (homo_leq (fun x => lexx x) (fun y x z hxy hyz => le_trans hxy hyz) step nm).
have hm := @compact_monotone_minimax l1joint S
  (fun n g => expect (A n) g) ne cS closedf mf.
have leftEq : (fun g : l1joint => ereal_sup [set v | exists n, v = expect (A n) g]) @` S =
  (fun g : l1joint => expect P g) @` S.
  apply/seteqP;
  split.
- move => v [g eg <- ];
    exists g => //;
    exact: (eqP g eg.2.2.1).
- move => v [g eg <- ];
    exists g => //;
    exact: esym (eqP g eg.2.2.1).
  rewrite leftEq in hm.
  have imageP : (fun g : l1joint => expect P g) @` S =
  [set v | exists g, exact_coupling d e g /\ v = expect P g] :=
  @exact_cost_image I J H K P d e.
  have e1 : transport P d e =
  ereal_inf ((fun g : l1joint => expect P g) @` S).
    change (ereal_inf [set v | exists g, exact_coupling d e g /\
    v = expect P g] =
    ereal_inf ((fun g : l1joint => expect P g) @` S)).
  have ee := congr1 (fun E : set (\bar R) => ereal_inf E) (esym imageP).
  exact ee.
  transitivity (ereal_sup [set v | exists n,
  v = ereal_inf ((fun g : l1joint => expect (A n) g) @` S)]).
- exact: eq_trans e1 hm.
- congr (ereal_sup _);
    apply/seteqP;
    split => [v [n -> ]|v [n -> ]];
    exists n;
  by rewrite (@exact_cost_image I J H K (A n) d e).
Qed.

Lemma transport_admissible_approximation
  (P : assertion (I * J)%type HK)
  (d : I -> 'End(H)) (e : J -> 'End(K)) :
  admissible P -> state_wf d -> state_wf e ->
  raw_mass d = raw_mass e ->
  exists A, bounded_approximation P A /\
  transport P d e =
  ereal_sup [set v | exists n, v = transport (A n) d e].
Proof.
move => ap wd we meq;
  have [A approx] := bounded_approximation_exists_statement ap.
exists A;
  split => //;
  exact: transport_bounded_approximation wd we meq approx.
Qed.
End Transport.

(* CemeteryDualOperators *)

Section CrossConstraints.
Context {H K : chsType}.
Local Notation HK := (@default_tchsType H K).
Definition ray_value (A : 'End(H)) (u : 'NS(H)) : R :=
  Re ([< (u : (H : hermitianType)) ; A (u : (H : hermitianType)) >]).

Lemma left_cross_nonpositive (A : 'End(H)) (B : 'End(K)) (v : 'NS(K)) :
  B \is hermlf ->
  (tensor_op A (\1 : 'End(K)) +
  tensor_op (\1 : 'End(H)) B : 'End(HK)) ⊑ 0 ->
  A + (Re ([< (v : (K : hermitianType)) ; B (v : (K : hermitianType)) >]))%:C *: (\1 : 'End(H)) ⊑ 0.
Proof.
move => hb /lef_dot cover;
  apply/lef_dot => u.
have h := cover (tenv (u : (H : hermitianType)) (v : (K : hermitianType)) : HK).
rewrite !lfunE /= !tenf_apply !dotpDr !tenv_dot !lfunE /=
  ns_dot mulr1 !linear0 in h.
have rv : [< (v : (K : hermitianType)) ;
  B (v : (K : hermitianType)) >] \is Num.real := (@hermlf_dotP K B hb (v : (K : hermitianType))).
rewrite !lfun_simp /= !dotpDr !dotpZr dotp0 (RRe_real rv).
by rewrite [X in _ + X <= _]mulrC;
  exact: h.
Qed.

Lemma right_cross_nonpositive (A : 'End(H)) (B : 'End(K)) (u : 'NS(H)) :
  A \is hermlf ->
  (tensor_op A (\1 : 'End(K)) +
  tensor_op (\1 : 'End(H)) B : 'End(HK)) ⊑ 0 ->
  B + (Re ([< (u : (H : hermitianType)) ; A (u : (H : hermitianType)) >]))%:C *: (\1 : 'End(K)) ⊑ 0.
Proof.
move => ha /lef_dot cover;
  apply/lef_dot => v.
have h := cover (tenv (u : (H : hermitianType)) (v : (K : hermitianType)) : HK).
rewrite !lfunE /= !tenf_apply !dotpDr !tenv_dot !lfunE /=
  ns_dot mul1r !linear0 in h.
have rv : [< (u : (H : hermitianType)) ;
  A (u : (H : hermitianType)) >] \is Num.real := (@hermlf_dotP H A ha (u : (H : hermitianType))).
rewrite !lfun_simp /= !dotpDr !dotpZr dotp0 (RRe_real rv).
by move: h;
  rewrite addrC [X in _ + X]mulrC.
Qed.

Lemma cemetery_scalar_nonpositive (A : 'End(H)) (B : 'End(K))
  (u : 'NS(H)) (v : 'NS(K)) :
  A \is hermlf -> B \is hermlf ->
  (tensor_op A (\1 : 'End(K)) +
  tensor_op (\1 : 'End(H)) B : 'End(HK)) ⊑ 0 ->
  Re ([< (u : (H : hermitianType)) ; A (u : (H : hermitianType)) >]) + Re ([< (v : (K : hermitianType)) ; B (v : (K : hermitianType)) >]) <= 0.
Proof.
move => ha hb /lef_dot cover.
have h := cover (tenv (u : (H : hermitianType)) (v : (K : hermitianType)) : HK).
rewrite !lfunE /= !tenf_apply !dotpDr !tenv_dot !lfunE /=
  !ns_dot mulr1 mul1r !linear0 in h.
rewrite - (lecR _ 0) rmorphD /=.
rewrite (RRe_real (@hermlf_dotP H A ha (u : (H : hermitianType))))
  (RRe_real (@hermlf_dotP K B hb (v : (K : hermitianType)))).
exact: h.
Qed.

End CrossConstraints.

(* CemeteryDualValues *)

Definition cemetery_value {H : chsType} (A : 'End(H)) : R :=
  Re (\Tr (A \o (cemetery_density H : 'End(H)))).

Lemma cemetery_value_ray {H : chsType} (A : 'End(H)) :
  cemetery_value A = Re ([< (@default_eb H); A (@default_eb H) >]).
Proof.
by rewrite /cemetery_value /cemetery_density outp_compr outp_trlf.
Qed.

Lemma live_bounded {I : countType} {H : chsType}
  (A : option I -> 'End(H)) :
  bounded (embed A) ->
  bounded (embed (fun i => A (Some i))).
Proof.
move => [ha [M [m0 mb]]];
  split;
  first by move => i;
  exact: ha.
exists M;
  split => // i;
  exact: mb.
Qed.

Lemma cemeteryDualValues_observable_shift_bounded {I : countType} {H : chsType}
  (A : I -> 'End(H)) (r : R) :
  bounded (embed A) ->
  bounded (embed (fun i => A i + r%:C *: (\1 : 'End(H)))).
Proof.
move => ba;
  change (bounded (shift r (embed A))).
exact: bounded_shift ba.
Qed.

Lemma observable_shift_expect {I : countType} {H : chsType}
  (A : I -> 'End(H)) (r : R) (d : I -> 'End(H)) :
  bounded (embed A) -> state_wf d ->
  expect (embed (fun i => A i + r%:C *: (\1 : 'End(H)))) d =
  (expect (embed A) d + (r * raw_mass d)%:E)%E.
Proof.
move => ba wd;
  change (expect (shift r (embed A)) d =
  (expect (embed A) d + (r * raw_mass d)%:E)%E).
exact (@expect_shift_statement I H r (embed A) d
  (admissible_bounded_statement ba) wd).
Qed.

Lemma cemetery_unary_expect {I : countType} {H : chsType}
  (A : option I -> 'End(H)) (d : I -> 'End(H)) :
  bounded (embed A) -> state_wf d ->
  expect (embed A) (cemetery_state d) =
  (expect (embed (fun i => A (Some i))) d +
  ((1 - raw_mass d) * cemetery_value (A None))%:E)%E.
Proof.
move => ba wd;
  have bl := live_bounded ba.
have wplus := (cemetery_state_normalized wd).1.
rewrite (bounded_expect_statement ba wplus) (bounded_expect_statement bl wd) - EFinD;
  congr EFin.
have he : (fun o => \Tr (A o \o cemetery_state d o)) =
    option_extend ((1 - raw_mass d)%:C *
      \Tr (A None \o (cemetery_density H : 'End(H))))
      (fun i => \Tr (A (Some i) \o d i)).
  apply/funext;
  case => [i|]//.
  by rewrite /cemetery_state /option_extend /= - comp_lfunZr linearZ.
rewrite he (option_extend_sum _ (bounded_trace_summable bl wd.1 wd.2.1)).
rewrite raddfD /= /cemetery_value.
have coeff (r : R) (z : C) : Re (r%:C * z) = r * Re z.
  by case: z => a b /=;
  rewrite mul0r subr0.
by rewrite coeff addrC.
Qed.

(* CemeteryDualConversion *)

Section Conversion.
Context {I J : countType} {H K : chsType}.
Local Notation HK := (@default_tchsType H K).
Variables (Phi : option I -> 'End(H)) (Psi : option J -> 'End(K)).
Definition normalized_left (i : I) : 'End(H) :=
  Phi (Some i) + (cemetery_value (Psi None))%:C *: (\1 : 'End(H)).
Definition normalized_right (j : J) : 'End(K) :=
  Psi (Some j) + (cemetery_value (Phi None))%:C *: (\1 : 'End(K)).
Definition normalized_multiplier : R :=
  - (cemetery_value (Phi None) + cemetery_value (Psi None)).

Lemma normalized_left_bounded :
  bounded (embed Phi) ->
  bounded (embed normalized_left).
Proof.
move => bp;
  exact: cemeteryDualValues_observable_shift_bounded (live_bounded bp).
Qed.
Lemma normalized_right_bounded :
  bounded (embed Psi) ->
  bounded (embed normalized_right).
Proof.
move => bp;
  exact: cemeteryDualValues_observable_shift_bounded (live_bounded bp).
Qed.

Lemma cemetery_cover_zero (Q : assertion (I * J)%type HK) i j :
  le (embed (raw_split Phi Psi)) (cemetery_cost Q) ->
  (i = None \/ j = None) ->
  raw_split Phi Psi (i, j) ⊑ 0.
Proof.
move => cover ci.
have hz : cemetery_cost Q (i, j) = block_zero.
  by case: ci => -> ;
  [case: j|case: i].
move: (cover (i, j)).2;
  by rewrite hz /compressed /embed
  /block_zero /block_embed /domain /finite_part /=
  !comp_lfun1l !comp_lfun1r.
Qed.

Lemma normalized_left_nonpositive (Q : assertion (I * J)%type HK) :
  bounded (embed Psi) ->
  le (embed (raw_split Phi Psi)) (cemetery_cost Q) ->
  forall i, normalized_left i ⊑ 0.
Proof.
move => bp cover i;
  rewrite /normalized_left cemetery_value_ray.
exact: (@left_cross_nonpositive H K (Phi (Some i)) (Psi None)
  (@NormalState.clone K (@default_eb K) _) (bp.1 None).1
  (cemetery_cover_zero cover (or_intror erefl))).
Qed.

Lemma normalized_right_nonpositive (Q : assertion (I * J)%type HK) :
  bounded (embed Phi) ->
  le (embed (raw_split Phi Psi)) (cemetery_cost Q) ->
  forall j, normalized_right j ⊑ 0.
Proof.
move => bp cover j;
  rewrite /normalized_right cemetery_value_ray.
exact: (@right_cross_nonpositive H K (Phi None) (Psi (Some j))
  (@NormalState.clone H (@default_eb H) _) (bp.1 None).1
  (cemetery_cover_zero cover (or_introl erefl))).
Qed.

Lemma normalized_multiplier_nonnegative (Q : assertion (I * J)%type HK) :
  bounded (embed Phi) ->
  bounded (embed Psi) ->
  le (embed (raw_split Phi Psi)) (cemetery_cost Q) ->
  0 <= normalized_multiplier.
Proof.
move => bp bq cover;
  rewrite /normalized_multiplier oppr_ge0 !cemetery_value_ray.
exact: (@cemetery_scalar_nonpositive H K (Phi None) (Psi None)
  (@NormalState.clone H (@default_eb H) _) (@NormalState.clone K (@default_eb K) _)
  (bp.1 None).1 (bq.1 None).1 (cemetery_cover_zero cover (or_introl erefl))).
Qed.

Lemma normalized_live_split :
  shift normalized_multiplier
  (embed (raw_split normalized_left normalized_right)) =
  embed (raw_split (fun i => Phi (Some i)) (fun j => Psi (Some j))).
Proof.
apply/funext => [[i j]];
  rewrite /shift /block_shift
  /embed /block_embed /domain /finite_part /=.
congr (Block _ _).
rewrite /raw_split /normalized_left /normalized_right /normalized_multiplier
  tenfDl tenfDr tenfZl tenfZr !tenf11 rmorphN rmorphD scaleNr scalerDl.
have alg (x y a b : 'End(HK)) : (x + a) + (y + b) - (b + a) = x + y.
  by rewrite addrACA (addrC b a) addrK.
exact: alg.
Qed.

Lemma normalized_live_cover (Q : assertion (I * J)%type HK) :
  le (embed (raw_split Phi Psi)) (cemetery_cost Q) ->
  le (shift normalized_multiplier
  (embed (raw_split normalized_left normalized_right))) Q.
Proof.
by move => cover;
  rewrite normalized_live_split;
  move => [i j];
  exact: (cover (Some i, Some j)).
Qed.

Lemma normalized_dual_value (d : I -> 'End(H)) (e : J -> 'End(K)) :
  bounded (embed Phi) ->
  bounded (embed Psi) ->
  state_wf d -> state_wf e ->
  (expect (embed normalized_left) d +
  expect (embed normalized_right) e +
  (normalized_multiplier *
  (raw_mass d + raw_mass e - 1))%:E)%E =
  (expect (embed Phi) (cemetery_state d) +
  expect (embed Psi) (cemetery_state e))%E.
Proof.
move => bp bq wd we.
rewrite /normalized_left /normalized_right
  (@observable_shift_expect I H (fun i => Phi (Some i)) (cemetery_value (Psi None)) d (live_bounded bp) wd)
  (@observable_shift_expect J K (fun j => Psi (Some j)) (cemetery_value (Phi None)) e (live_bounded bq) we)
  (cemetery_unary_expect bp wd) (cemetery_unary_expect bq we).
rewrite (bounded_expect_statement (live_bounded bp) wd)
  (bounded_expect_statement (live_bounded bq) we) - !EFinD.
congr EFin;
  rewrite /normalized_multiplier;
  ring.
Qed.

End Conversion.

(* ConicImage *)

Section ProperImage.
Context {E : normedVectType C} {F : normedModType C}.
Lemma closed_image_bounded_preimages (A : set E) (f : E -> F) :
  closed A -> continuous f ->
  (forall r : C, exists s : C,
  forall x, A x -> `|f x| <= r -> `|x| <= s) ->
  closed (f @` A).
Proof.
move => cA cf bounded y cy.
have [s bs] := bounded (`|y| + 1).
pose B := A `&` [set x : E | `|x| <= s].
have cb : compact B.
  rewrite /B setIC;
  apply: compact_closedI;
  first exact: compact_norm_le.
  exact: cA.
have cc : closed (f @` B).
  apply: compact_closed;
  first exact: norm_hausdorff.
  apply: continuous_compact => //;
  apply/continuous_subspaceT;
  exact: cf.
suff hy : (f @` B) y.
  by case: hy => x [Ax bx] fx;
  exists x.
apply: cc => U Uy.
have lt1 : `|y| < `|y| + 1 by rewrite ltrDl.
have ny : \forall z \near y, `|z| < `|y| + 1.
  have idy : (fun z : F => z) @ (nbhs y) --> y.
    exact: cvg_id.
  exact: (@cvgr_norm_lt C F F (nbhs y) _ (fun z : F => z) y idy _ lt1).
have [z [[x Ax fxz] [Uz bz]]] := cy (U `&` [set z : F | `|z| < `|y| + 1]) (filterI Uy ny).
exists z;
  split => //;
  exists x => //;
  split => //.
apply: bs => //;
  apply/ltW;
  by rewrite fxz.
Qed.
Lemma closed_norm_sphere (r : C) : closed [set x : E | `|x| = r].
Proof.
change (closed ((fun x : E => `|x|) @^-1` [set r])).
apply: preimage_closed => [x _|];
  first exact: norm_continuous.
apply: closed1;
  exact: norm_hausdorff.
Qed.

Lemma cone_linear_lower_bound (A : set E) (f : {linear E -> F}) :
  closed A -> continuous f ->
  (forall (t : C) x, 0 <= t -> A x -> A (t *: x)) ->
  (forall x, A x -> f x = 0 -> x = 0) ->
  exists c : C, 0 < c /\ forall x, A x -> c * `|x| <= `|f x|.
Proof.
move => cA cf scaleA ker.
pose S := A `&` [set x : E | `|x| = 1].
have cS : compact S.
  apply: (@subclosed_compact _ S [set x : E | `|x| <= 1]).
- apply: closedI => //;
    exact: closed_norm_sphere.
- exact: compact_norm_le.
- by move => x [Ax nx];
    rewrite /= nx.
  case: (pselect (S !=set0)) => [nS|nS];
    last first.
  exists 1;
    split => //x Ax.
  have x0 : x = 0.
    apply/eqP;
    apply/negPn/negP => xn.
    apply: nS;
    exists (`|x|^-1 *: x);
    split.
- apply: scaleA => //;
    by rewrite invr_ge0 normr_ge0.
- exact: normfZV xn.
  by rewrite x0 linear0 !normr0 mulr0.
  pose B := (fun x : E => `|f x|) @` S.
  have cB : compact B.
  apply: continuous_compact => //;
    apply/continuous_subspaceT.
  apply: continuous_comp_simp => //;
    exact: norm_continuous.
  have rB : B `<=` [set` Num.real] by move => r[x _ <- ];
    exact: normr_real.
  have nB : B !=set0 by case: nS => x Sx;
    exists (`|f x|);
    exists x.
  have [c [z [Az nz] <- ] cm] := extNum_compact_min rB cB nB.
  have fnz : f z != 0.
  apply/eqP => fz;
    have z0 := ker z Az fz.
  move: nz;
    by rewrite /= z0 normr0 => /eqP;
    rewrite eq_sym oner_eq0.
  have cp : 0 < `|f z| by rewrite normr_gt0.
  exists (`|f z|);
    split => //x Ax.
  case: (eqVneq x 0) => [ -> |xn];
    first by rewrite linear0 !normr0 mulr0.
  pose y := `|x|^-1 *: x.
  have ys : S y.
  split.
- apply: scaleA => //;
    by rewrite invr_ge0 normr_ge0.
- exact: normfZV xn.
  have bys : B (`|f y|) by exists y.
  have hc := cm (`|f y|) bys.
  have xp : 0 < `|x| by rewrite normr_gt0.
  move: hc;
    rewrite /y linearZ/= normrZ normfV normr_id.
  by rewrite [_^-1 * _]mulrC ler_pdivlMr.
Qed.

Lemma closed_linear_cone_image (A : set E) (f : {linear E -> F}) :
  closed A -> continuous f ->
  (forall (t : C) x, 0 <= t -> A x -> A (t *: x)) ->
  (forall x, A x -> f x = 0 -> x = 0) -> closed (f @` A).
Proof.
move => cA cf scaleA ker.
have [c [cp lb]] := cone_linear_lower_bound cA cf scaleA ker.
apply: closed_image_bounded_preimages => //r;
  exists(c^-1 * r) => x Ax fx.
have l := le_trans (lb x Ax) fx.
by move: l;
  rewrite mulrC - ler_pdivlMr// [_ / _]mulrC.
Qed.
End ProperImage.

Section HermitianFiniteFamilies.
Context {I : finType} {E : hermitianType}.
Let F := {ffun I -> E}.
Definition family_dot (x y : F) := \sum_i [<x i; y i>].
Lemma family_dot_ge0 (v : F) : 0 <= family_dot v v.
Proof.
by rewrite /family_dot sumr_ge0// => i _;
  exact: ge0_dotp.
Qed.
Lemma family_dot_eq0 (v : F) : (family_dot v v == 0) = (v == 0).
Proof.
apply/eqb_iff;
  split => [/eqP h|/eqP -> ].
- have nn : forall i : I, true -> 0 <= [<v i;
    v i>] by move => i _;
    exact: ge0_dotp.
  have hv := psumr_eq0P nn h.
  apply/eqP/ffunP => i;
    rewrite ffunE.
  apply/eqP;
    by have /eqP hh := hv i isT;
    move: hh;
    rewrite dotp_eq0.
- by rewrite /family_dot big1// => i _;
    rewrite ffunE dotp00.
Qed.
Lemma family_dot_conj (u v : F) : (family_dot u v)^* = family_dot v u.
Proof.
rewrite /family_dot rmorph_sum;
  apply: eq_bigr => i _.
exact: conj_dotp.
Qed.
Lemma family_dot_linear (u : F) : linear_for *%R (family_dot u).
Proof.
move => a v w;
  rewrite /family_dot /= mulr_sumr - big_split/=.
by apply: eq_bigr => i _;
  rewrite !ffunE dotpDr dotpZr.
Qed.
#[local] HB.instance Definition _ := Vector.copy F {ffun I -> E}.
Definition family_hermitianMixin := @Vector_isHermitianSpace.Build F
  family_dot family_dot_ge0 family_dot_eq0 family_dot_conj family_dot_linear.
Definition family_hermitianType : hermitianType := HB.pack F family_hermitianMixin.
End HermitianFiniteFamilies.

Section HermitianProduct.
Context {E F : hermitianType}.
Let T := (E * F)%type.
Definition pair_dot (x y : T) := [<x.1; y.1>] + [<x.2; y.2>].
Lemma pair_dot_ge0 (v : T) : 0 <= pair_dot v v.
Proof.
by rewrite /pair_dot addr_ge0 ?ge0_dotp.
Qed.
Lemma pair_dot_eq0 (v : T) : (pair_dot v v == 0) = (v == 0).
Proof.
by rewrite /pair_dot paddr_eq0 ?ge0_dotp// !dotp_eq0 - pair_eqE.
Qed.
Lemma pair_dot_conj (u v : T) : (pair_dot u v)^* = pair_dot v u.
Proof.
rewrite /pair_dot rmorphD.
congr (_ + _); exact: conj_dotp.
Qed.
Lemma pair_dot_linear (u : T) : linear_for *%R (pair_dot u).
Proof.
move => a v w;
  rewrite /pair_dot/= !dotpDr !dotpZr;
  ring.
Qed.
#[local] HB.instance Definition _ := Vector.copy T (E * F)%type.
Definition pair_hermitianMixin := @Vector_isHermitianSpace.Build T
  pair_dot pair_dot_ge0 pair_dot_eq0 pair_dot_conj pair_dot_linear.
Definition pair_hermitianType : hermitianType := HB.pack T pair_hermitianMixin.
End HermitianProduct.

(* FiniteSeparation *)

Section NearestPoint.
Context {E : normedVectType C}.

Lemma compact_translated_ball (x : E) (r : C) :
  compact [set y : E | `|x - y| <= r].
Proof.
have eqset : [set y : E | `|x - y| <= r] =
    (fun z : E => x - z) @` [set z : E | `|z| <= r].
  rewrite predeqE => y;
  split => [hy|[z hz <- ]].
- exists (x - y) => //;
    by rewrite /= opprB addrCA subrr addr0.
- by rewrite /= opprB addrCA subrr addr0.
  rewrite eqset;
    apply: continuous_compact.
- apply/continuous_subspaceT.
  move => z;
    apply: continuousB;
    [exact: cst_continuous|exact: id_continuous].
- exact: compact_norm_le.
Qed.

Lemma distance_continuous (x : E) : continuous (fun y : E => `|x - y|).
Proof.
apply: continuous_comp_simp;
  last exact: norm_continuous.
move => y;
  apply: continuousB;
  [exact: cst_continuous|exact: id_continuous].
Qed.

Lemma closest_point (A : set E) (x : E) : closed A -> A !=set0 ->
  exists y, A y /\ forall z, A z -> `|x - y| <= `|x - z|.
Proof.
move => cA [a Aa].
pose r := `|x - a|.
pose B := A `&` [set y : E | `|x - y| <= r].
have cb : compact B.
  rewrite /B setIC;
  apply: compact_closedI;
  first exact: compact_translated_ball.
  exact: cA.
pose S := (fun y : E => `|x - y|) @` B.
have cs : compact S.
  apply: continuous_compact;
  last exact: cb.
  apply/continuous_subspaceT.
  exact: distance_continuous.
have sr : S `<=` [set` Num.real].
  by move => v [y _ <- ];
  exact: normr_real.
have sn : S !=set0 by exists r;
  exists a => //;
  split => //;
  exact: lexx.
have [v [y [Ay hy] <- ] ym] := extNum_compact_min sr cs sn.
exists y;
  split => // z Az.
case: (boolP (`|x - z| <= r)) => [zr|zr].
- apply: ym;
    by exists z => //;
    split.
- apply: le_trans hy _;
    apply/ltW.
  by rewrite real_ltNge ?normr_real.
Qed.

End NearestPoint.

Lemma small_slope_ge0 (a b : C) : a \is Num.real -> 0 <= b ->
  (forall t : C, 0 < t -> t <= 1 -> 0 <= a + t * b) -> 0 <= a.
Proof.
move => ar b0 H;
  case: (boolP (0 <= a)) => // na.
have a0 : a < 0 by rewrite (real_ltNge ar real0);
  exact: na.
pose d := 1 + b - a.
have d0 : 0 < d.
  have p1 : 0 < 1 + b := ltr_wpDr b0 ltr01.
  apply: (lt_le_trans p1).
  by rewrite /d lerDl oppr_ge0;
  exact: ltW a0.
have dn : d != 0 by rewrite gt_eqF.
pose t := - a/d.
have t0 : 0 < t by rewrite /t divr_gt0// oppr_gt0.
have t1 : t <= 1.
  rewrite /t ler_pdivrMr// mul1r /d lerDr.
  exact: addr_ge0 ler01 b0.
have h := H t t0 t1.
have hpos : 0 <= (a + t * b) * d by exact: mulr_ge0 h (ltW d0).
have algebra : (a + t * b) * d = a * (1 - a).
  rewrite /t /d;
  field;
  ring.
have p1a : 0 < 1 - a by rewrite subr_gt0;
  exact: lt_trans a0 ltr01.
have hneg : a * (1 - a) < 0 by rewrite (pmulr_llt0 _ p1a).
rewrite algebra in hpos.
by move: hneg;
  rewrite (real_ltNge (ger0_real hpos) real0) hpos.
Qed.

Section HilbertSeparation.
Context {E : hermitianType}.

Lemma norm_square_sub_real (a b : E) (t : C) : t \is Num.real ->
  `|a - t *: b| ^+ 2 = `|a| ^+ 2 -
  t * ([<a; b>] + [<b; a>]) + t ^+ 2 * `|b| ^+ 2.
Proof.
move => tr.
rewrite - !dotp_norm dotpBl !dotpBr !dotpZl !dotpZr conj_Creal//.
ring.
Qed.

Lemma nearest_direction (a b : E) :
  (forall t : C, 0 < t -> t <= 1 -> `|a| <= `|a - t *: b|) ->
  [<a; b>] + [<b; a>] <= 0.
Proof.
move => h.
pose s := [<a;
  b>] + [<b;
  a>].
have sr : s \is Num.real.
  apply/CrealP.
  rewrite /s rmorphD [RHS]addrC.
  congr (_ + _); exact: conj_dotp.
have nsr : - s \is Num.real by rewrite rpredN.
have bsq : 0 <= `|b|^+2 by rewrite exprn_ge0.
have ns := @small_slope_ge0 ( - s) (`|b|^+2) nsr bsq.
have slope : forall t : C, 0 < t -> t <= 1 -> 0 <= - s + t * `|b|^+2.
  move => t t0 t1.
  have tr : t \is Num.real := gtr0_real t0.
  have h2 : `|a|^+2 <= `|a - t *: b|^+2.
    by rewrite ler_pXn2r ?nnegrE ?normr_ge0//;
    exact: h t t0 t1.
  rewrite norm_square_sub_real// in h2.
  have eqal : `|a|^+2 - t * s + t^+2 * `|b|^+2 =
    `|a|^+2 + t * ( - s + t * `|b|^+2) by ring.
  move: h2;
  rewrite - /s eqal lerDl pmulr_rge0//.
have nsg : 0 <= - s := ns slope.
by move: nsg;
  rewrite oppr_ge0.
Qed.

Lemma nearest_convex_direction (A : set E) (x p : E) :
  A p -> (forall z, A z -> `|x - p| <= `|x - z|) ->
  (forall y z (t : C), A y -> A z -> 0 <= t -> t <= 1 ->
  A ((1 - t) *: y + t *: z)) ->
  forall y, A y -> [<x - p; y - p>] + [<y - p; x - p>] <= 0.
Proof.
move => Ap closest cvx y Ay;
  apply: nearest_direction => t t0 t1.
have zA := cvx _ _ _ Ap Ay (ltW t0) t1.
have h := closest _ zA.
have ez : x - ((1 - t) *: p + t *: y) = (x - p) - t *: (y - p).
  rewrite scalerBl scale1r scalerBr !opprD !opprK !addrA.
  by rewrite addrAC.
by rewrite ez in h.
Qed.

Lemma closed_convex_separation (A : set E) (x : E) :
  closed A -> A !=set0 -> ~ A x ->
  (forall y z (t : C), A y -> A z -> 0 <= t -> t <= 1 ->
  A ((1 - t) *: y + t *: z)) ->
  exists v p, A p /\
  [<v; p>] + [<p; v>] < [<v; x>] + [<x; v>] /\
  forall y, A y -> [<v; y>] + [<y; v>] <= [<v; p>] + [<p; v>].
Proof.
move => cA nA nx cvx.
have [p [Ap closest]] := @closest_point E A x cA nA.
pose v := x - p.
have hdir := nearest_convex_direction Ap closest cvx.
exists v, p;
  split => //;
  split.
- have v0 : v != 0.
    apply/eqP => zv;
    apply: nx.
    have xp : x = p by apply/eqP;
    rewrite - subr_eq0;
    exact/eqP.
    by rewrite xp.
  have hn : 0 < `|v|^+2 by rewrite exprn_gt0// normr_gt0.
  rewrite - subr_gt0.
  have es : ([<v; x>] + [<x; v>]) - ([<v; p>] + [<p; v>]) =
      `|v|^+2 + `|v|^+2.
    rewrite - !dotp_norm /v.
    rewrite !dotpBl !dotpBr;
    ring.
  by rewrite es addr_gt0.
- move => y Ay;
    have hy := hdir y Ay.
  have es : [<v;
    y - p>] + [<y - p;
    v>] =
      ([<v; y>] + [<y; v>]) - ([<v; p>] + [<p; v>]).
    rewrite !dotpBl !dotpBr;
    ring.
  move: hy;
    rewrite - /v es subr_le0;
    exact.
Qed.

Lemma closed_cone_separation (A : set E) (x : E) :
  closed A -> A 0 -> ~ A x ->
  (forall y z, A y -> A z -> A (y + z)) ->
  (forall (t : C) y, 0 <= t -> A y -> A (t *: y)) ->
  exists v, 0 < [<v; x>] + [<x; v>] /\
  forall y, A y -> [<v; y>] + [<y; v>] <= 0.
Proof.
move => cA A0 nx addA scaleA.
have cvx : forall y z (t : C), A y -> A z ->
    0 <= t -> t <= 1 -> A ((1 - t) *: y + t *: z).
  move => y z t Ay Az t0 t1;
  apply: addA.
- apply: scaleA => //;
    by rewrite subr_ge0.
- exact: scaleA t0 Az.
  have nA : A !=set0 by exists 0.
  have [v [p [Ap [strict hy]]]] := closed_convex_separation cA nA nx cvx.
  have h0 := hy 0 A0.
  rewrite dotp0 dot0p add0r in h0.
  have h2 := hy (p + p) (addA _ _ Ap Ap).
  have eq2 : [<v;
    p + p>] + [<p + p;
    v>] =
    ([<v; p>] + [<p; v>]) + ([<v; p>] + [<p; v>]).
  rewrite !dotpDl !dotpDr;
    ring.
  have hp : [<v;
    p>] + [<p;
    v>] = 0.
  apply/eqP;
    rewrite eq_le h0 andbT.
  move: h2;
    rewrite eq2 - {3}(add0r ([<v; p>] + [<p; v>])) lerD2r;
    exact.
  exists v;
    split.
- by move: strict;
    rewrite hp.
- by move => y Ay;
    have := hy y Ay;
    rewrite hp.
Qed.

End HilbertSeparation.

(* FinitePackingCone *)

Definition finite_packing_certificate_statement : Prop :=
  forall (I J : finType) (H K : chsType)
  (d : I -> 'End(H)) (e : J -> 'End(K))
  (C : (I * J)%type -> 'End(tensor_space H K)) (a : R),
  (forall i, d i \is psdlf) -> (forall j, e j \is psdlf) ->
  (forall ij, C ij \is psdlf) ->
  (forall g : (I * J)%type -> 'End(tensor_space H K),
  (forall ij, g ij \is psdlf) ->
  (forall i, (\sum_j @ptracef2 H H K
  (@default_tchsType H K) (@default_tchsType H K) (g (i, j))) ⊑ d i) ->
  (forall j, (\sum_i @ptracef1 H K K
  (@default_tchsType H K) (@default_tchsType H K) (g (i, j))) ⊑ e j) ->
  (\sum_ij Re (\Tr (C ij \o g ij))) < a) ->
  exists (Y : I -> 'End(H)) (Z : J -> 'End(K)),
  (forall i, Y i \is psdlf) /\ (forall j, Z j \is psdlf) /\
  (forall ij, C ij ⊑ tensor_op (Y ij.1) 1 +
  tensor_op 1 (Z ij.2)) /\
  (\sum_i Re (\Tr (Y i \o d i))) +
  (\sum_j Re (\Tr (Z j \o e j))) < a.

Section HilbertTrace.
Context {U : chsType}.
Lemma hs_pair_trace (A X : 'End(U)) : X \is hermlf ->
  @dotp (@lfun_hermitianType U U) A X +
  @dotp (@lfun_hermitianType U U) X A = \Tr ((A + A^A) \o X).
Proof.
move => hx.
change (\tr (h2mx (A^A \o X)) + \tr(h2mx (X^A \o A)) = \Tr ((A + A^A) \o X)).
rewrite - !lftrace_ebE (hermlf_adjE hx) comp_lfunDl linearD/=.
by rewrite [\Tr(X \o A)]lftraceC addrC.
Qed.
Lemma sym_operator_hermitian (A : 'End(U)) : A + A^A \is hermlf.
Proof.
by apply/hermlfP;
  rewrite adjfD adjfK addrC.
Qed.
Lemma hermitian_trace_product_real (A X : 'End(U)) :
  A \is hermlf -> X \is hermlf -> \Tr (A \o X) \is Num.real.
Proof.
move => ha hx;
  rewrite CrealE - lftrace_adj adjf_comp
  (hermlf_adjE ha) (hermlf_adjE hx) lftraceC.
exact: eqxx.
Qed.
End HilbertTrace.

Section FinitePacking.
Context {I J : finType} {H K : chsType}.
Let HK := @default_tchsType H K.
Let G := @family_hermitianType [the finType of (I * J)%type] (@lfun_hermitianType HK HK).
Let L := @family_hermitianType I (@lfun_hermitianType H H).
Let Rhs := @family_hermitianType J (@lfun_hermitianType K K).
Let Sc : hermitianType := [the hermitianType of C^o].
Let D := @pair_hermitianType (@pair_hermitianType G L) (@pair_hermitianType Rhs Sc).
Let O := @pair_hermitianType (@pair_hermitianType L Rhs) Sc.
Variable C : (I * J)%type -> 'End(HK).

Definition packing_domain (x : D) : Prop :=
  (forall ij, x.1.1 ij \is psdlf) /\
  (forall i, x.1.2 i \is psdlf) /\
  (forall j, x.2.1 j \is psdlf) /\ 0 <= x.2.2.
Definition packing_map (x : D) : O :=
  (([ffun i => (\sum_j @ptracef2 H H K
  HK HK (x.1.1 (i, j))) + x.1.2 i],
  [ffun j => (\sum_i @ptracef1 H K K
  HK HK (x.1.1 (i, j))) + x.2.1 j]),
  (\sum_ij \Tr (C ij \o x.1.1 ij)) - x.2.2).

Lemma packing_map_linear : linear packing_map.
Proof.
move => a x y;
  apply: congr2 => /=.
- apply: congr2;
    apply/ffunP => i;
    rewrite /packing_map/= !ffunE/=.
  + under eq_bigr do rewrite !ffunE linearP/=.
    rewrite big_split scalerDr scaler_sumr.
    by rewrite addrACA.
  + under eq_bigr do rewrite !ffunE linearP/=.
    rewrite big_split scalerDr scaler_sumr.
    by rewrite addrACA.
- rewrite /packing_map/= scalerBr.
  rewrite /GRing.scale/=.
  have es : (\sum_ij \Tr (C ij \o (a *: x.1.1 + y.1.1) ij)) =
    a * (\sum_ij \Tr (C ij \o x.1.1 ij)) + (\sum_ij \Tr (C ij \o y.1.1 ij)).
    rewrite mulr_sumr - big_split;
    apply: eq_bigr => ij _.
    by rewrite !ffunE comp_lfunDr - comp_lfunZr !linearD !linearZ/=.
  rewrite es;
    ring.
Qed.

HB.instance Definition _ := GRing.isLinear.Build hermitian.C D O *:%R packing_map packing_map_linear.

Lemma packing_domain_closed : closed [set x : D | packing_domain x].
Proof.
have -> : [set x : D | packing_domain x] =
  (\bigcap_ij [set x : D | x.1.1 ij \is psdlf]) `&`
  ((\bigcap_i [set x : D | x.1.2 i \is psdlf]) `&`
  ((\bigcap_j [set x : D | x.2.1 j \is psdlf]) `&`
  [set x : D | 0 <= x.2.2])).
  rewrite predeqE => x;
  split => [[g[u[v t]]]|[g[u[v t]]]].
- split;
    first by move => ij _;
    exact: g.
    split;
    first by move => i _;
    exact: u.
    split => //;
    by move => j _;
    exact: v.
- split;
    first by move => ij;
    apply: g.
    split;
    first by move => i;
    apply: u.
    split => //;
    by move => j;
    apply: v.
  apply: closedI.
- apply: closed_bigI => ij _.

  refine (@preimage_closed D [the topologicalType of 'End(HK)] (fun x : D => x.1.1 ij) [set A | A \is psdlf] _ _);
    last exact: closed_psdlf.
  move => x _.
  apply: linear_continuousP => a u v;
    by rewrite /= !ffunE.
- apply: closedI.
  + apply: closed_bigI => i _.
    change (closed ((fun x : D => x.1.2 i) @^-1` [set A | A \is psdlf])).
    apply: (@preimage_closed D [the topologicalType of 'End(H)] (fun x : D => x.1.2 i) [set A | A \is psdlf]) => [x _|];
      last exact: closed_psdlf.
    apply: linear_continuousP => a u v;
      by rewrite /= !ffunE.
  + apply: closedI.
    * apply: closed_bigI => j _.
      change (closed ((fun x : D => x.2.1 j) @^-1` [set A | A \is psdlf])).
      apply: (@preimage_closed D [the topologicalType of 'End(K)] (fun x : D => x.2.1 j) [set A | A \is psdlf]) => [x _|];
        last exact: closed_psdlf.
      apply: linear_continuousP => a u v;
        by rewrite /= !ffunE.
    * change (closed ((fun x : D => x.2.2) @^-1` [set t | 0 <= t])).
      apply: (@preimage_closed D [the topologicalType of hermitian.C^o]
        (fun x : D => x.2.2) [set t : hermitian.C^o|0 <= t]) => [x _|];
        last exact: cclosed_ge.
      apply: linear_continuousP => a u v;
        by [].
Qed.

Lemma packing_domain0 : packing_domain 0.
Proof.
split;
  first by move => ij;
  rewrite /= !ffunE psdlfE.
split;
  first by move => i;
  rewrite /= !ffunE psdlfE.
split;
  first by move => j;
  rewrite /= !ffunE psdlfE.
exact: lexx.
Qed.
Lemma packing_domainD x y : packing_domain x -> packing_domain y -> packing_domain (x + y).
Proof.
move => [gx[ux[vx tx]]][gy[uy[vy ty]]];
  repeat split => /=.
- by move => ij;
    rewrite ffunE;
    apply: psdlfD.
- by move => i;
    rewrite ffunE;
    apply: psdlfD.
- by move => j;
    rewrite ffunE;
    apply: psdlfD.
- exact: addr_ge0 tx ty.
Qed.
Lemma packing_domainZ (t : hermitian.C) x :
  0 <= t -> packing_domain x -> packing_domain (t *: x).
Proof.
move => t0[g[u[v s]]];
  repeat split => /=.
- by move => ij;
    rewrite ffunE;
    apply: psdlfZ.
- by move => i;
    rewrite ffunE;
    apply: psdlfZ.
- by move => j;
    rewrite ffunE;
    apply: psdlfZ.
- exact: mulr_ge0 t0 s.
Qed.

Lemma packing_map_kernel x : packing_domain x -> packing_map x = 0 -> x = 0.
Proof.
move => [gx[ux[vx tx]]] eqm.
have row i : (\sum_j @ptracef2 H H K HK HK (x.1.1 (i, j))) + x.1.2 i = 0.
  have := congr1 (fun z : O => z.1.1 i) eqm.
  by rewrite /packing_map/= !ffunE.
have gz : x.1.1 = 0.
  apply/ffunP => [[i j]];
  rewrite ffunE.
  have trow := congr1 (@lftrace H) (row i).
  rewrite linearD/= linear_sum/= linear0 in trow.
  have ep : (\sum_j \Tr (x.1.1 (i, j))) + \Tr (x.1.2 i) = 0.
    move: trow;
    congr (_ + _ = 0);
    apply: eq_bigr => k _.
    exact: esym (trlf_ptrace2f _).
  have sn : 0 <= (\sum_j \Tr (x.1.1 (i, j))).
    apply: sumr_ge0 => k _;
    exact: psdlf_trlf (gx (i, k)).
  have pn : 0 <= \Tr (x.1.2 i) := psdlf_trlf (ux i).
  have st : (\sum_j \Tr (x.1.1 (i, j))) = 0.
    move/eqP : ep;
    rewrite paddr_eq0// => /andP[/eqP s0 _];
    exact: s0.
  have nn : forall k : J, true -> 0 <= \Tr(x.1.1(i, k)).
    by move => k _;
    exact: psdlf_trlf (gx (i, k)).
  have tt := psumr_eq0P nn st.
  apply/eqP/trlf0_eq0;
  split;
  first exact: psdlf_ge0 (gx (i, j)).
  exact: tt j isT.
have uz : x.1.2 = 0.
  apply/ffunP => i;
  rewrite ffunE.
  have := row i;
  rewrite gz;
  under eq_bigr do rewrite ffunE linear0.
  by rewrite big1// add0r.
have vz : x.2.1 = 0.
  apply/ffunP => j;
  rewrite ffunE.
  have := congr1 (fun z : O => z.1.2 j) eqm.
  rewrite /packing_map/= !ffunE gz.
  under eq_bigr do rewrite ffunE linear0.
  by rewrite big1// add0r.
have rz : x.2.2 = 0.
  have := congr1 (fun z : O => z.2) eqm.
  rewrite /packing_map/= gz.
  under eq_bigr do rewrite ffunE comp_lfun0r linear0.
  rewrite big1// sub0r => eqn.
  by apply: (can_inj opprK);
  rewrite oppr0.
by rewrite (surjective_pairing x) (surjective_pairing x.1) (surjective_pairing x.2) gz uz vz rz.
Qed.

Lemma packing_cone_closed : closed (packing_map @` [set x : D | packing_domain x]).
Proof.
apply: closed_linear_cone_image.
- exact: packing_domain_closed.
- exact: linear_continuous.
- exact: packing_domainZ.
- exact: packing_map_kernel.
Qed.

Lemma packing_cone_separator (y : O) :
  ~ (packing_map @` [set x : D | packing_domain x]) y ->
  exists v : O, 0 < [<v; y>] + [<y; v>] /\
  forall x, packing_domain x -> [<v; packing_map x>] + [<packing_map x; v>] <= 0.
Proof.
move => ny.
have A0 : (packing_map @` [set x : D | packing_domain x]) 0.
  exists 0;
  first exact: packing_domain0;
  exact: linear0.
have addA : forall a b,
  (packing_map @` [set x : D | packing_domain x]) a ->
  (packing_map @` [set x : D | packing_domain x]) b ->
  (packing_map @` [set x : D | packing_domain x]) (a + b).
  move => a b[x Ax <- ][z Az <- ];
  exists (x + z);
  first exact: packing_domainD Ax Az.
  exact: linearD.
have scaleA : forall (t : hermitian.C) a, 0 <= t ->
  (packing_map @` [set x : D | packing_domain x]) a ->
  (packing_map @` [set x : D | packing_domain x]) (t *: a).
  move => t a t0[x Ax <- ];
  exists(t *: x);
  first exact: packing_domainZ t0 Ax.
  exact: linearZ.
have[v[vpos nonpos]] := @closed_cone_separation O
  (packing_map @` [set x : D | packing_domain x]) y
  packing_cone_closed A0 ny addA scaleA.
exists v;
  split => //x Ax;
  apply: nonpos;
  by exists x.
Qed.

End FinitePacking.

(* FinitePackingDualityBase *)

Section FinitePacking.
Context {I J : finType} {H K : chsType}.
Let HK := @default_tchsType H K.
Let G := @family_hermitianType [the finType of (I * J)%type] (@lfun_hermitianType HK HK).
Let L := @family_hermitianType I (@lfun_hermitianType H H).
Let Rhs := @family_hermitianType J (@lfun_hermitianType K K).
Let Sc : hermitianType := [the hermitianType of C^o].
Let D := @pair_hermitianType (@pair_hermitianType G L) (@pair_hermitianType Rhs Sc).
Let O := @pair_hermitianType (@pair_hermitianType L Rhs) Sc.
Variable C : (I * J)%type -> 'End(HK).

Lemma packing_pairing (v : O) (d : L) (e : Rhs) (r : hermitian.C^o) :
  (forall i, d i \is hermlf) -> (forall j, e j \is hermlf) ->
  r \is Num.real ->
  @dotp O v ((d, e), r) + @dotp O ((d, e), r) v =
  (\sum_i \Tr ((v.1.1 i + (v.1.1 i)^A) \o d i)) +
  (\sum_j \Tr ((v.1.2 j + (v.1.2 j)^A) \o e j)) +
  (v.2 + (v.2)^*) * r.
Proof.
move => hd he rr.
have l : (\sum_i @dotp (@lfun_hermitianType H H) (v.1.1 i) (d i)) +
  (\sum_i @dotp (@lfun_hermitianType H H) (d i) (v.1.1 i)) =
  (\sum_i \Tr ((v.1.1 i + (v.1.1 i)^A) \o d i)).
  rewrite - big_split;
  apply: eq_bigr => i _;
  exact: hs_pair_trace (hd i).
have re : (\sum_j @dotp (@lfun_hermitianType K K) (v.1.2 j) (e j)) +
  (\sum_j @dotp (@lfun_hermitianType K K) (e j) (v.1.2 j)) =
  (\sum_j \Tr ((v.1.2 j + (v.1.2 j)^A) \o e j)).
  rewrite - big_split;
  apply: eq_bigr => j _;
  exact: hs_pair_trace (he j).
rewrite - l - re.
change (((\sum_i @dotp (@lfun_hermitianType H H) (v.1.1 i) (d i)) +
  (\sum_j @dotp (@lfun_hermitianType K K) (v.1.2 j) (e j)) + (v.2)^* * r) +
  ((\sum_i @dotp (@lfun_hermitianType H H) (d i) (v.1.1 i)) +
  (\sum_j @dotp (@lfun_hermitianType K K) (e j) (v.1.2 j)) + r^* * v.2) =
  ((\sum_i @dotp (@lfun_hermitianType H H) (v.1.1 i) (d i)) +
  (\sum_i @dotp (@lfun_hermitianType H H) (d i) (v.1.1 i))) +
  ((\sum_j @dotp (@lfun_hermitianType K K) (v.1.2 j) (e j)) +
  (\sum_j @dotp (@lfun_hermitianType K K) (e j) (v.1.2 j))) +
  (v.2 + (v.2)^*) * r).
rewrite (conj_Creal rr);
  ring.
Qed.

Definition ray_left (i : I) (X : 'End(H)) : D :=
  ((0, [ffun k => if k == i then X else 0]), (0, 0)).
Definition ray_right (j : J) (X : 'End(K)) : D :=
  ((0, 0), ([ffun k => if k == j then X else 0], 0)).
Definition ray_scalar : D := ((0, 0), (0, 1)).
Definition ray_joint (ij : I * J) (X : 'End(HK)) : D :=
  (([ffun kl => if kl == ij then X else 0], 0), (0, 0)).

Lemma ray_left_domain i X : X \is psdlf -> @packing_domain I J H K (ray_left i X).
Proof.
move => px;
  split;
  first by move => ij;
  rewrite /= ffunE psdlfE.
split.
- move => k.
  rewrite /ray_left /= ffunE.
  case: (k == i).
  + exact: px.
  + exact: (@gef0_psd H (0 : 'End(H)) (lexx _)).
-
  split;
    first by move => j;
    rewrite /= ffunE psdlfE.
  exact: lexx.
Qed.
Lemma ray_right_domain j X : X \is psdlf -> @packing_domain I J H K (ray_right j X).
Proof.
move => px;
  split;
  first by move => ij;
  rewrite /= ffunE psdlfE.
split;
  first by move => i;
  rewrite /= ffunE psdlfE.
split;
  first by move => k;
  rewrite /ray_right /= ffunE;
  case: (k == j);
  [exact: px|exact: (@gef0_psd K (0 : 'End(K)) (lexx _))].
exact: lexx.
Qed.
Lemma ray_scalar_domain : @packing_domain I J H K ray_scalar.
Proof.
split;
  first by move => ij;
  rewrite /= ffunE psdlfE.
split;
  first by move => i;
  rewrite /= ffunE psdlfE.
split;
  first by move => j;
  rewrite /= ffunE psdlfE.
exact: ler01.
Qed.
Lemma ray_joint_domain ij X : X \is psdlf -> @packing_domain I J H K (ray_joint ij X).
Proof.
move => px;
  split;
  first by move => kl;
  rewrite /ray_joint /= ffunE;
  case: (kl == ij);
  [exact: px|exact: (@gef0_psd HK (0 : 'End(HK)) (lexx _))].
split;
  first by move => i;
  rewrite /= ffunE psdlfE.
split;
  first by move => j;
  rewrite /= ffunE psdlfE.
exact: lexx.
Qed.

Lemma ray_left_map i X : @packing_map I J H K C (ray_left i X) =
  (([ffun k => if k == i then X else 0], 0), 0).
Proof.
rewrite /packing_map /ray_left/=;
  apply: congr2 => /=.
- apply: congr2.
  + apply/ffunP => k;
      rewrite !ffunE.
    under eq_bigr do rewrite ffunE linear0.
    by rewrite big1// add0r.
  + apply/ffunP => k;
      rewrite !ffunE.
    under eq_bigr do rewrite ffunE linear0.
    by rewrite big1// add0r.
- under eq_bigr do rewrite ffunE ?comp_lfun0r ?linear0.
  by rewrite big1// ?subr0.
Qed.
Lemma ray_right_map j X : @packing_map I J H K C (ray_right j X) =
  ((0, [ffun k => if k == j then X else 0]), 0).
Proof.
rewrite /packing_map /ray_right/=;
  apply: congr2 => /=.
- apply: congr2.
  + apply/ffunP => k;
      rewrite !ffunE.
    under eq_bigr do rewrite ffunE linear0.
    by rewrite big1// add0r.
  + apply/ffunP => k;
      rewrite !ffunE.
    under eq_bigr do rewrite ffunE linear0.
    by rewrite big1// add0r.
- under eq_bigr do rewrite ffunE ?comp_lfun0r ?linear0.
  by rewrite big1// ?subr0.
Qed.
Lemma ray_scalar_map : @packing_map I J H K C ray_scalar = ((0, 0), - 1).
Proof.
rewrite /packing_map /ray_scalar/=;
  apply: congr2 => /=.
- apply: congr2;
    apply/ffunP => k;
    rewrite !ffunE.
  + under eq_bigr do rewrite ffunE linear0.
    by rewrite big1// add0r.
  + under eq_bigr do rewrite ffunE linear0.
    by rewrite big1// add0r.
- under eq_bigr do rewrite ffunE ?comp_lfun0r ?linear0.
  by rewrite big1// ?sub0r.
Qed.

Lemma ray_joint_map ij X : @packing_map I J H K C (ray_joint ij X) =
  (([ffun k => if k == ij.1 then @ptracef2 H H K HK HK X else 0],
  [ffun k => if k == ij.2 then @ptracef1 H K K HK HK X else 0]),
  \Tr(C ij \o X)).
Proof.
case: ij => i j;
  rewrite /packing_map /ray_joint/=;
  apply: congr2 => /=.
- apply: congr2;
    apply/ffunP => k;
    rewrite !ffunE.
  + rewrite addr0.
    case: eqP => [ -> |ki].
    * rewrite (bigD1 j)//= ?ffunE eqxx.
      have bz : (\sum_(l | l != j) @ptracef2 H H K HK HK
        (([ffun kl => if kl == (i, j) then X else 0]) (i, l))) = 0.
        apply: big1 => l /negbTE lj.
        by rewrite ?ffunE - pair_eqE/= eqxx lj/= linear0.
      by rewrite bz addr0.
    * have ki' : k != i by apply/eqP.
      apply: big1 => l _;
        rewrite ?ffunE - pair_eqE/=.
      by rewrite (negPf ki')/= linear0.
  + rewrite addr0.
    case: eqP => [ -> |kj].
    * rewrite (bigD1 i)//= ?ffunE eqxx.
      have bz : (\sum_(l | l != i) @ptracef1 H K K HK HK
        (([ffun kl => if kl == (i, j) then X else 0]) (l, j))) = 0.
        apply: big1 => l /negbTE li.
        by rewrite ?ffunE - pair_eqE/= eqxx li/= linear0.
      by rewrite bz addr0.
    * have kj' : k != j by apply/eqP.
      apply: big1 => l _;
        rewrite ?ffunE - pair_eqE/=.
      by rewrite (negPf kj') andbF/= linear0.
- rewrite subr0 (bigD1 (i, j))//= ?ffunE eqxx.
  have bz : (\sum_(kl | kl != (i, j)) \Tr(C kl \o
    ([ffun p => if p == (i, j) then X else 0]) kl)) = 0.
    apply: big1 => kl /negbTE klne.
    by rewrite ?ffunE klne comp_lfun0r linear0.
  by rewrite bz addr0.
Qed.

Lemma trace_delta_left (A : I -> 'End(H)) i X :
  (\sum_k \Tr(A k \o (if k == i then X else 0))) = \Tr(A i \o X).
Proof.
rewrite (bigD1 i)//= eqxx.
have bz : (\sum_(k | k != i) \Tr(A k \o (if k == i then X else 0))) = 0.
  apply: big1 => k /negbTE ki;
  by rewrite ki comp_lfun0r linear0.
by rewrite bz addr0.
Qed.
Lemma trace_delta_right (A : J -> 'End(K)) j X :
  (\sum_k \Tr(A k \o (if k == j then X else 0))) = \Tr(A j \o X).
Proof.
rewrite (bigD1 j)//= eqxx.
have bz : (\sum_(k | k != j) \Tr(A k \o (if k == j then X else 0))) = 0.
  apply: big1 => k /negbTE kj;
  by rewrite kj comp_lfun0r linear0.
by rewrite bz addr0.
Qed.
Lemma ray_left_pairing (v : O) i X : X \is hermlf ->
  @dotp O v (packing_map C (ray_left i X)) +
  @dotp O (packing_map C (ray_left i X)) v =
  \Tr((v.1.1 i + (v.1.1 i)^A) \o X).
Proof.
move => hx.
have hd : forall k, ([ffun k => if k == i then X else 0] : L) k \is hermlf.
  move => k;
  rewrite ffunE;
  case: (k == i);
  first exact: hx.
  exact: psdlf_herm (@gef0_psd H (0 : 'End(H)) (lexx _)).
have he : forall j, (0 : Rhs) j \is hermlf.
  move => j;
  rewrite ffunE;
  exact: psdlf_herm (@gef0_psd K (0 : 'End(K)) (lexx _)).
rewrite ray_left_map (packing_pairing v hd he real0).
under eq_bigr do rewrite ffunE.
rewrite trace_delta_left.
have bz : (\sum_j \Tr((v.1.2 j + (v.1.2 j)^A) \o (0 : Rhs) j)) = 0.
  apply: big1 => j _;
  by rewrite ffunE ?comp_lfun0r ?linear0.
by rewrite bz mulr0 !addr0.
Qed.
Lemma ray_right_pairing (v : O) j X : X \is hermlf ->
  @dotp O v (packing_map C (ray_right j X)) +
  @dotp O (packing_map C (ray_right j X)) v =
  \Tr((v.1.2 j + (v.1.2 j)^A) \o X).
Proof.
move => hx.
have hd : forall i, (0 : L) i \is hermlf.
  move => i;
  rewrite ffunE;
  exact: psdlf_herm (@gef0_psd H (0 : 'End(H)) (lexx _)).
have he : forall k, ([ffun k => if k == j then X else 0] : Rhs) k \is hermlf.
  move => k;
  rewrite ffunE;
  case: (k == j);
  first exact: hx.
  exact: psdlf_herm (@gef0_psd K (0 : 'End(K)) (lexx _)).
rewrite ray_right_map (packing_pairing v hd he real0).
have bz : (\sum_i \Tr((v.1.1 i + (v.1.1 i)^A) \o (0 : L) i)) = 0.
  apply: big1 => i _;
  by rewrite ffunE ?comp_lfun0r ?linear0.
rewrite bz add0r.
under eq_bigr do rewrite ffunE.
by rewrite trace_delta_right mulr0 addr0.
Qed.
Lemma ray_scalar_pairing (v : O) :
  @dotp O v (packing_map C ray_scalar) +
  @dotp O (packing_map C ray_scalar) v = - (v.2 + (v.2)^*).
Proof.
have hd : forall i, (0 : L) i \is hermlf.
  move => i;
  rewrite ffunE;
  exact: psdlf_herm (@gef0_psd H (0 : 'End(H)) (lexx _)).
have he : forall j, (0 : Rhs) j \is hermlf.
  move => j;
  rewrite ffunE;
  exact: psdlf_herm (@gef0_psd K (0 : 'End(K)) (lexx _)).
have rn : ( - 1 : hermitian.C) \is Num.real by rewrite realN;
  exact: real1.
rewrite ray_scalar_map (packing_pairing v hd he rn).
have bl : (\sum_i \Tr((v.1.1 i + (v.1.1 i)^A) \o (0 : L) i)) = 0.
  apply: big1 => i _;
  by rewrite ffunE ?comp_lfun0r ?linear0.
have br : (\sum_j \Tr((v.1.2 j + (v.1.2 j)^A) \o (0 : Rhs) j)) = 0.
  apply: big1 => j _;
  by rewrite ffunE ?comp_lfun0r ?linear0.
by rewrite bl br !add0r mulrN1.
Qed.
Lemma ray_joint_pairing (v : O) ij X :
  C ij \is hermlf -> X \is hermlf ->
  @dotp O v (packing_map C (ray_joint ij X)) +
  @dotp O (packing_map C (ray_joint ij X)) v =
  \Tr((tensor_op (v.1.1 ij.1 + (v.1.1 ij.1)^A) 1 +
  tensor_op 1 (v.1.2 ij.2 + (v.1.2 ij.2)^A)) \o X) +
  (v.2 + (v.2)^*) * \Tr(C ij \o X).
Proof.
move => hc hx.
have h2 : @ptracef2 H H K HK HK X \is hermlf.
  apply/hermlfP;
  by rewrite - ptracef2_adj (hermlf_adjE hx).
have h1 : @ptracef1 H K K HK HK X \is hermlf.
  apply/hermlfP;
  by rewrite - ptracef1_adj (hermlf_adjE hx).
have hd : forall k, ([ffun k => if k == ij.1 then @ptracef2 H H K HK HK X else 0] : L) k \is hermlf.
  move => k;
  rewrite ffunE;
  case: (k == ij.1);
  first exact: h2.
  exact: psdlf_herm (@gef0_psd H (0 : 'End(H)) (lexx _)).
have he : forall k, ([ffun k => if k == ij.2 then @ptracef1 H K K HK HK X else 0] : Rhs) k \is hermlf.
  move => k;
  rewrite ffunE;
  case: (k == ij.2);
  first exact: h1.
  exact: psdlf_herm (@gef0_psd K (0 : 'End(K)) (lexx _)).
rewrite ray_joint_map (packing_pairing v hd he (hermitian_trace_product_real hc hx)).
under eq_bigr do rewrite ffunE.
rewrite trace_delta_left.
under eq_bigr do rewrite ffunE.
by rewrite trace_delta_right tensor_pairing_statement.
Qed.

Definition dual_left (v : O) i : 'End(H) := - (v.1.1 i + (v.1.1 i)^A).
Definition dual_right (v : O) j : 'End(K) := - (v.1.2 j + (v.1.2 j)^A).
Definition dual_scalar (v : O) : hermitian.C := v.2 + (v.2)^*.
Lemma separator_positive_left (v : O) :
  (forall x, packing_domain x ->
  @dotp O v (packing_map C x) + @dotp O (packing_map C x) v <= 0) ->
  forall i, dual_left v i \is psdlf.
Proof.
move => hv i;
  apply/gef0_psd/lef_psdtr => X px.
have p := hv _ (ray_left_domain i px).
rewrite (ray_left_pairing v i (psdlf_herm px)) in p.
by rewrite /dual_left comp_lfun0l linear0 comp_lfunNl linearN/= oppr_ge0.
Qed.
Lemma separator_positive_right (v : O) :
  (forall x, packing_domain x ->
  @dotp O v (packing_map C x) + @dotp O (packing_map C x) v <= 0) ->
  forall j, dual_right v j \is psdlf.
Proof.
move => hv j;
  apply/gef0_psd/lef_psdtr => X px.
have p := hv _ (ray_right_domain j px).
rewrite (ray_right_pairing v j (psdlf_herm px)) in p.
by rewrite /dual_right comp_lfun0l linear0 comp_lfunNl linearN/= oppr_ge0.
Qed.
Lemma separator_positive_scalar (v : O) :
  (forall x, packing_domain x ->
  @dotp O v (packing_map C x) + @dotp O (packing_map C x) v <= 0) ->
  0 <= dual_scalar v.
Proof.
move => hv;
  have p := hv _ ray_scalar_domain.
by move: p;
  rewrite ray_scalar_pairing oppr_le0.
Qed.

Lemma separator_dominance (v : O) :
  (forall ij, C ij \is hermlf) ->
  (forall x, packing_domain x ->
  @dotp O v (packing_map C x) + @dotp O (packing_map C x) v <= 0) ->
  forall ij, (dual_scalar v) *: C ij ⊑
  tensor_op (dual_left v ij.1) 1 +
  tensor_op 1 (dual_right v ij.2).
Proof.
move => hc hv ij;
  apply/lef_psdtr => X px.
have p := hv _ (ray_joint_domain ij px).
rewrite (ray_joint_pairing v (hc ij) (psdlf_herm px)) in p.
rewrite /dual_left /dual_right /dual_scalar
  tenfNl tenfNr - opprD comp_lfunNl linearN/= - comp_lfunZl linearZ/=.
by rewrite - subr_le0 opprK addrC.
Qed.

Lemma packing_point_outside (d : L) (e : Rhs) (a : R) :
  (forall ij, C ij \is psdlf) ->
  (forall g : (I * J)%type -> 'End(HK),
  (forall ij, g ij \is psdlf) ->
  (forall i, (\sum_j @ptracef2 H H K HK HK (g (i, j))) ⊑ d i) ->
  (forall j, (\sum_i @ptracef1 H K K HK HK (g (i, j))) ⊑ e j) ->
  (\sum_ij Re (\Tr(C ij \o g ij))) < a) ->
  ~(packing_map C @` [set x : D|packing_domain x]) ((d, e), a%:C).
Proof.
move => pc hb [x [gx[px[qx r0]]] eqm].
have row i : (\sum_j @ptracef2 H H K HK HK (x.1.1(i, j))) +
  x.1.2 i = d i.
  have := congr1 (fun z : O => z.1.1 i) eqm.
  by rewrite /packing_map/= ffunE.
have col j : (\sum_i @ptracef1 H K K HK HK (x.1.1(i, j))) +
  x.2.1 j = e j.
  have := congr1 (fun z : O => z.1.2 j) eqm.
  by rewrite /packing_map/= ffunE.
have rl i : (\sum_j @ptracef2 H H K HK HK (x.1.1(i, j))) ⊑ d i.
  rewrite - (row i) levDl;
  exact: psdlf_ge0 (px i).
have cl j : (\sum_i @ptracef1 H K K HK HK (x.1.1(i, j))) ⊑ e j.
  rewrite - (col j) levDl;
  exact: psdlf_ge0 (qx j).
have strict := hb x.1.1 gx rl cl.
have se : (\sum_ij \Tr(C ij \o x.1.1 ij)) - x.2.2 = a%:C.
  have := congr1 (fun z : O => z.2) eqm.
  by rewrite /packing_map/=.
have co : a%:C <= (\sum_ij \Tr(C ij \o x.1.1 ij)).
  rewrite - se gerBl;
  exact: r0.
have realtr ij : \Tr(C ij \o x.1.1 ij) \is Num.real.
  exact: hermitian_trace_product_real (psdlf_herm (pc ij)) (psdlf_herm (gx ij)).
have coR : a <= (\sum_ij Re (\Tr(C ij \o x.1.1 ij))).
  have eqs : (\sum_ij \Tr(C ij \o x.1.1 ij)) =
      (\sum_ij Re (\Tr(C ij \o x.1.1 ij)))%:C.
    rewrite raddf_sum;
    apply: eq_bigr => ij _;
    exact: esym (RRe_real (realtr ij)).
  by move: co;
  rewrite eqs lecR.
by move: strict;
  rewrite (le_gtF coR).
Qed.

Lemma finite_packing_raw_certificate (d : L) (e : Rhs) (a : R) :
  (forall i, d i \is psdlf) -> (forall j, e j \is psdlf) ->
  (forall ij, C ij \is psdlf) ->
  (forall g : (I * J)%type -> 'End(HK),
  (forall ij, g ij \is psdlf) ->
  (forall i, (\sum_j @ptracef2 H H K HK HK (g (i, j))) ⊑ d i) ->
  (forall j, (\sum_i @ptracef1 H K K HK HK (g (i, j))) ⊑ e j) ->
  (\sum_ij Re (\Tr(C ij \o g ij))) < a) ->
  exists (Y : I -> 'End(H)) (Z : J -> 'End(K)) (alpha : hermitian.C),
  (forall i, Y i \is psdlf) /\ (forall j, Z j \is psdlf) /\
  0 < alpha /\
  (forall ij, alpha *: C ij ⊑ tensor_op (Y ij.1) 1 +
  tensor_op 1 (Z ij.2)) /\
  (\sum_i \Tr(Y i \o d i)) + (\sum_j \Tr(Z j \o e j)) < alpha * a%:C.
Proof.
move => pd pe pc hb.
have ny := packing_point_outside pc hb.
have[v[vp hv]] := @packing_cone_separator I J H K C ((d, e), a%:C) ny.
have yp := separator_positive_left hv.
have zp := separator_positive_right hv.
have al0 := separator_positive_scalar hv.
have dom := separator_dominance (fun ij => psdlf_herm (pc ij)) hv.
pose obj := (\sum_i \Tr(dual_left v i \o d i)) +
            (\sum_j \Tr(dual_right v j \o e j)).
have obj0 : 0 <= obj.
  apply: addr_ge0;
  apply: sumr_ge0 => i _.
- exact: trlfM_ge0 (psdlf_ge0 (yp i)) (psdlf_ge0 (pd i)).
- exact: trlfM_ge0 (psdlf_ge0 (zp i)) (psdlf_ge0 (pe i)).
  have ve : @dotp O v ((d, e), a%:C) + @dotp O ((d, e), a%:C) v =
  dual_scalar v * a%:C - obj.
  have ar : a%:C \is Num.real by apply/complex_realP;
    exists a.
  rewrite (packing_pairing v (fun i => psdlf_herm (pd i)) (fun j => psdlf_herm (pe j)) ar).
  have yl : (\sum_i \Tr(dual_left v i \o d i)) =
    - (\sum_i \Tr((v.1.1 i + (v.1.1 i)^A) \o d i)).
    rewrite - sumrN;
    apply: eq_bigr => i _.
    by rewrite /dual_left comp_lfunNl linearN.
  have zr : (\sum_j \Tr(dual_right v j \o e j)) =
    - (\sum_j \Tr((v.1.2 j + (v.1.2 j)^A) \o e j)).
    rewrite - sumrN;
    apply: eq_bigr => j _.
    by rewrite /dual_right comp_lfunNl linearN.
  rewrite /dual_scalar /obj yl zr;
    ring.
  have oblt : obj < dual_scalar v * a%:C by move: vp;
    rewrite ve subr_gt0.
  have alne : dual_scalar v != 0.
  apply/eqP => az;
    move: oblt;
    by rewrite az mul0r (le_gtF obj0).
  have alp : 0 < dual_scalar v by rewrite lt0r alne al0.
  exists (dual_left v), (dual_right v), (dual_scalar v).
  split;
    first exact: yp.
  split;
    first exact: zp.
  split;
    first exact: alp.
  split;
    [exact: dom|exact: oblt].
Qed.

End FinitePacking.

(* FinitePackingNormalization *)

Section Finite.
Context {I J : finType} {H K : chsType}.
Local Notation HK := (@default_tchsType H K).
Lemma finite_packing_normalization
  (d : I -> 'End(H)) (e : J -> 'End(K))
  (cost : I * J -> 'End(HK)) (a : R)
  (Y : I -> 'End(H)) (Z : J -> 'End(K)) (alpha : C) :
  (forall i, d i \is psdlf) -> (forall j, e j \is psdlf) ->
  (forall i, Y i \is psdlf) -> (forall j, Z j \is psdlf) ->
  0 < alpha ->
  (forall ij, alpha *: cost ij ⊑ tensor_op (Y ij.1) \1 + tensor_op \1 (Z ij.2)) ->
  (\sum_i \Tr(Y i \o d i)) + (\sum_j \Tr(Z j \o e j)) < alpha * a%:C ->
  exists (Y' : I -> 'End(H)) (Z' : J -> 'End(K)),
  (forall i, Y' i \is psdlf) /\ (forall j, Z' j \is psdlf) /\
  (forall ij, cost ij ⊑ tensor_op (Y' ij.1) \1 + tensor_op \1 (Z' ij.2)) /\
  (\sum_i Re (\Tr(Y' i \o d i))) +
  (\sum_j Re (\Tr(Z' j \o e j))) < a.
Proof.
move => pd pe py pz alpos cover obj.
have ali : 0 < (alpha^-1)%R by rewrite invr_gt0.
have alne : alpha != 0 by rewrite (gt_eqF alpos).
exists (fun i => (alpha^-1)%R *: Y i), (fun j => (alpha^-1)%R *: Z j).
split;
  first by move => i;
  apply: psdlfZ;
  [exact: ltW ali|exact: py].
split;
  first by move => j;
  apply: psdlfZ;
  [exact: ltW ali|exact: pz].
split.
- move => ij;
    have h := lef_pscale2lP ali (cover ij).
  rewrite (@tenfZl H H K K HK HK (\1 : 'End(K)) (alpha^-1)%R (Y ij.1))
    (@tenfZr H H K K HK HK (\1 : 'End(H)) (alpha^-1)%R (Z ij.2)) - scalerDr.
  by move: h;
    rewrite scalerA (mulVf alne) scale1r.
- have onorm :
    (\sum_i \Tr(((alpha^-1)%R *: Y i) \o d i)) +
    (\sum_j \Tr(((alpha^-1)%R *: Z j) \o e j)) < a%:C.
    under [\sum_i _]eq_bigr do rewrite - comp_lfunZl linearZ/=.
    under [\sum_j _]eq_bigr do rewrite - comp_lfunZl linearZ/=.
    rewrite - !mulr_sumr - mulrDr (@ltr_pdivrMl [the numFieldType of C] alpha a%:C _ alpos).
    exact: obj.
  move: onorm;
    rewrite ltcE => /andP[_ h].
  by move: h;
    rewrite raddfD !raddf_sum/=.
Qed.
End Finite.

(* FinitePackingDuality *)

Lemma finite_packing_certificate : finite_packing_certificate_statement.
Proof.
move => I J H K d e cost a pd pe pc hb.
pose df := [ffun i => d i].
pose ef := [ffun j => e j].
have pd' : forall i, df i \is psdlf by move => i;
  rewrite /df ffunE;
  exact: pd.
have pe' : forall j, ef j \is psdlf by move => j;
  rewrite /ef ffunE;
  exact: pe.
have hb' : forall g : (I * J)%type -> 'End(@default_tchsType H K),
  (forall ij, g ij \is psdlf) ->
  (forall i, (\sum_j @ptracef2 H H K (@default_tchsType H K)
    (@default_tchsType H K) (g (i, j))) ⊑ df i) ->
  (forall j, (\sum_i @ptracef1 H K K (@default_tchsType H K)
    (@default_tchsType H K) (g (i, j))) ⊑ ef j) ->
  (\sum_ij Re (\Tr(cost ij \o g ij))) < a.
  move => g pg rows cols;
  apply: (hb g pg).
- move => i;
    move: (rows i);
    by rewrite /df ffunE.
- move => j;
    move: (cols j);
    by rewrite /ef ffunE.
  have [Y[Z[alpha[py[pz[alpos[cov obj]]]]]]] :=
  @finite_packing_raw_certificate I J H K cost df ef a pd' pe' pc hb'.
  have [Y'[Z'[py'[pz'[cov' obj']]]]] :=
  @finite_packing_normalization
  I J H K df ef cost a Y Z alpha pd' pe' py pz alpos cov obj.
  exists Y', Z';
    split;
    first exact: py'.
  split;
    first exact: pz'.
  split;
    first exact: cov'.
  have el : (\sum_i Re (\Tr(Y' i \o df i))) =
          (\sum_i Re (\Tr(Y' i \o d i))).
  apply: eq_bigr => i _;
    by rewrite /df ffunE.
  have er : (\sum_j Re (\Tr(Z' j \o ef j))) =
          (\sum_j Re (\Tr(Z' j \o e j))).
  apply: eq_bigr => j _;
    by rewrite /ef ffunE.
  by move: obj';
    rewrite el er.
Qed.

(* PartialWeakDuality *)

Lemma nonpositive_trace_state_order {H : chsType}
  (A d e : 'End(H)) : A ⊑ 0 -> d ⊑ e ->
  \Tr (A \o e) <= \Tr (A \o d).
Proof.
move => az de.
have residual : e - d \is psdlf by rewrite psdlfE subv_ge0.
have h := @lef_psdtr H A (0 : 'End(H)) az (e - d) residual.
move: h.
rewrite comp_lfunDr comp_lfunNr linearD /= linearN /=.
rewrite comp_lfun0l linear0.
by rewrite subr_le0.
Qed.

Lemma nonpositive_expect_state_order {I : countType} {H : chsType}
  (A : I -> 'End(H)) (d e : I -> 'End(H)) :
  bounded (embed A) ->
  (forall i, A i ⊑ 0) ->
  state_wf d -> state_wf e -> state_le d e ->
  (expect (embed A) e <= expect (embed A) d)%E.
Proof.
move => ba az wd we de.
rewrite (bounded_expect_statement ba we) (bounded_expect_statement ba wd) lee_fin.
have h : sum (fun i => \Tr (A i \o e i)) <=
    sum (fun i => \Tr (A i \o d i)).
  apply: summable_sum_le.
- exact: bounded_trace_summable ba we.1 we.2.1.
- exact: bounded_trace_summable ba wd.1 wd.2.1.
- move => i;
    exact: nonpositive_trace_state_order (az i) (de i).
  move: h;
    by rewrite lecE /= => /andP[_].
Qed.

Lemma generic_split_expect {I J : countType} {H K : chsType}
  (A : I -> 'End(H)) (B : J -> 'End(K))
  (g : (I * J)%type -> 'End(@default_tchsType H K)) :
  bounded (embed A) ->
  bounded (embed B) -> state_wf g ->
  expect (embed (raw_split A B)) g =
  (expect (embed A) (marginal_left g) +
  expect (embed B) (marginal_right g))%E.
Proof.
move => ba bb wg;
  have [wl wr] := marginals_wf_statement wg.
rewrite (bounded_expect_statement (split_bounded ba bb) wg) (bounded_expect_statement ba wl)
  (bounded_expect_statement bb wr) - EFinD;
  congr EFin.
by rewrite (split_trace_pairing ba bb wg) raddfD.
Qed.

Lemma partial_weak_duality {I J : countType} {H K : chsType}
  (Q : assertion (I * J)%type (@default_tchsType H K))
  (d : I -> 'End(H)) (e : J -> 'End(K))
  (g : (I * J)%type -> 'End(@default_tchsType H K))
  (A : I -> 'End(H)) (B : J -> 'End(K)) (lambda : R) :
  admissible Q ->
  bounded (embed A) ->
  bounded (embed B) ->
  (forall i, A i ⊑ 0) -> (forall j, B j ⊑ 0) -> 0 <= lambda ->
  le (shift lambda (embed (raw_split A B))) Q ->
  partial_coupling 1 d e g ->
  (expect (embed A) d +
  expect (embed B) e +
  (lambda * (raw_mass d + raw_mass e - 1))%:E <=
  expect Q g)%E.
Proof.
move => aq ba bb na nb l0 ord
  [b0 [wd [we [wg [db [eb [ld [re defect]]]]]]]].
have [wl wr] := marginals_wf_statement wg.
have al := nonpositive_expect_state_order ba na wl wd ld.
have br := nonpositive_expect_state_order bb nb wr we re.
have ml : raw_mass d + raw_mass e - 1 <= raw_mass g.
  by rewrite lerBlDr (addrC (raw_mass g) 1);
  exact: defect.
have sl := split_bounded ba bb.
apply: (le_trans _ (expect_mono_statement (shift_admissible_statement lambda (admissible_bounded_statement sl)) aq wg ord)).
rewrite (expect_shift_statement lambda (admissible_bounded_statement sl) wg) (generic_split_expect ba bb wg).
apply: leeD;
  first exact: leeD al br.
by rewrite lee_fin;
  apply: ler_wpM2l.
Qed.

(* CountablePacking *)

Lemma raw_mass_add (I : countType) (H : chsType) (f g : I -> 'End(H)) :
  summable f -> summable g ->
  raw_mass (fun i => f i + g i) =
  raw_mass f + raw_mass g.
Proof.
move => sf sg;
  rewrite /raw_mass !(raw_trace_sum sf)
  !(raw_trace_sum sg) (raw_trace_sum (summable_funD sf sg)).
change (Re (\Tr(sum (Summable.build sf + Summable.build sg))) =
  Re (\Tr(sum (Summable.build sf))) +
  Re (\Tr(sum (Summable.build sg)))).
by rewrite summable_sumD linearD/= raddfD.
Qed.

Lemma residual_wf (I : countType) (H : chsType) (d : I -> 'End(H)) (m : I -> 'End(H)) :
  state_wf d -> state_wf m ->
  state_le m d ->
  state_wf (fun i => d i - m i).
Proof.
move => wd wm md;
  split.
- by move => i;
    rewrite psdlfE subv_ge0;
    exact: md.
- split;
    first exact: raw_difference_summable wm.2.1 wd.2.1.
  rewrite (raw_mass_difference wm.2.1 wd.2.1).
  apply: (le_trans _ wd.2.2);
    rewrite lerBlDr lerDl.
  exact: raw_mass_ge0 wm.
Qed.

Section Completion.
Context {I J : countType} {H K : chsType}.
Local Notation HK := (@default_tchsType H K).

Lemma marginal_add (f g : I * J -> 'End(HK)) :
  (forall ij, f ij \is psdlf) -> (forall ij, g ij \is psdlf) ->
  summable f -> summable g ->
  marginal_left (fun ij => f ij + g ij) =
  (fun i => marginal_left f i + marginal_left g i) /\
  marginal_right (fun ij => f ij + g ij) =
  (fun j => marginal_right f j + marginal_right g j).
Proof.
move => pf pg sf sg;
  split;
  apply/funext => i.
- rewrite /marginal_left;
    under eq_sum do rewrite linearD/=.
  exact: (summable_sumD
    (Summable.build ((summable_curry (left_map_summable pf sf)).1 i))
    (Summable.build ((summable_curry (left_map_summable pg sg)).1 i))).
- rewrite /marginal_right;
    under eq_sum do rewrite linearD/=.
  exact: (summable_sumD
    (Summable.build ((summable_curry_swap (right_map_summable pf sf)).1 i))
    (Summable.build ((summable_curry_swap (right_map_summable pg sg)).1 i))).
Qed.

Lemma packing_completion (d : I -> 'End(H)) (e : J -> 'End(K))
  (g : I * J -> 'End(HK)) :
  state_wf d -> state_wf e ->
  raw_mass d = raw_mass e ->
  state_wf g ->
  state_le (marginal_left g) d ->
  state_le (marginal_right g) e ->
  exists h, exact_coupling d e h /\ state_le g h.
Proof.
move => wd we meq wg ml mr.
have [wl wr] := marginals_wf_statement wg.
have [mgl mgr] := marginals_mass_statement wg.
pose dl := fun i => d i - marginal_left g i.
pose er := fun j => e j - marginal_right g j.
have wdl : state_wf dl := residual_wf wd wl ml.
have wer : state_wf er := residual_wf we wr mr.
have req : raw_mass dl = raw_mass er.
  by rewrite /dl /er (raw_mass_difference wl.2.1 wd.2.1)
    (raw_mass_difference wr.2.1 we.2.1) meq mgl mgr.
pose r := product_coupling dl er.
have [_ [_ [wf [rl rr]]]] := product_coupling_statement wdl wer req.
pose h := fun ij => g ij + r ij.
have ph : forall ij, h ij \is psdlf.
  move => ij;
  rewrite /h;
  exact: (psdlfD (wg.1 ij) (wf.1 ij)).
have sh : summable h := summable_funD wg.2.1 wf.2.1.
have [hl hr] := marginal_add wg.1 wf.1 wg.2.1 wf.2.1.
have hl' : marginal_left h = d.
  rewrite hl rl;
  apply/funext => i;
  by rewrite /dl addrC subrK.
have hr' : marginal_right h = e.
  rewrite hr rr;
  apply/funext => j;
  by rewrite /er addrC subrK.
exists h;
  split.
- split => //;
    split => //;
    split;
    last by split.
  split => //;
    split => //.
  by rewrite - (left_marginal_mass ph sh) hl';
    exact: wd.2.2.
- move => ij;
    rewrite /h - subv_ge0 addrAC subrr add0r - psdlfE;
    exact: wf.1.
Qed.
End Completion.

Section FiniteExtension.
Context {I : countType} {V : completeNormedModType C}.
Variable (S : {fset I}).
Definition extend_finite (g : S -> V) (i : I) : V :=
  match insub i with Some j => g j | None => 0 end.
Lemma extend_finiteE (g : S -> V) (i : S) : extend_finite g (val i) = g i.
Proof.
by rewrite /extend_finite valK.
Qed.
Lemma extend_finite_out (g : S -> V) (i : I) :
  i \notin S -> extend_finite g i = 0.
Proof.
move => ni;
  rewrite /extend_finite;
  case: insubP => [j ji e|nj]//.
by move: ni;
  rewrite - e (valP j).
Qed.
Lemma extend_finite_summable (g : S -> V) : summable (extend_finite g).
Proof.
apply: fin_suppf_summable.
apply: (sub_finite_set (B := [set` S]));
  last exact: finite_fset.
move => i hi;
  case: (boolP (i \in S)) => // ni.
move: hi;
  by rewrite /suppf /= (extend_finite_out _ ni) eqxx.
Qed.
Lemma extend_finite_sum (g : S -> V) : sum (extend_finite g) = \sum_i g i.
Proof.
rewrite (fin_supp_sum (extend_finite_out g)) /psum.
by apply: eq_bigr => i _;
  exact: extend_finiteE.
Qed.
End FiniteExtension.

Section Reward.
Context {I : countType} {H : chsType}.
Variable (B : I -> 'End(H)).
Definition reward (g : I -> 'End(H)) : R :=
  Re (sum (fun i => \Tr (B i \o g i))).

Lemma reward_positive (g : I -> 'End(H)) :
  bounded (embed B) ->
  (forall i, B i \is psdlf) ->
  (forall i, g i \is psdlf) -> summable g -> 0 <= reward g.
Proof.
move => bb pb pg sg;
  have h : (0 : C) <= sum (fun i => \Tr (B i \o g i)).
  rewrite - (summable_sum_cst0 (I := I) (V := C)).
  apply: summable_sum_le;
  [exact: summable_zero_subproof|exact: bounded_trace_summable bb pg sg|].
  move => i;
  have pos : (0 : 'End(H)) ⊑ B i by rewrite - psdlfE;
  exact: pb.
  have h := lef_psdtr _ _ pos (g i) (pg i).
  by move: h;
  rewrite comp_lfun0l linear0.
by move: h;
  rewrite lecE/= => /andP[_].
Qed.

Lemma reward_mono (f g : I -> 'End(H)) :
  bounded (embed B) ->
  (forall i, B i \is psdlf) ->
  (forall i, f i \is psdlf) -> (forall i, g i \is psdlf) ->
  summable f -> summable g -> state_le f g -> reward f <= reward g.
Proof.
move => bb pb pf pg sf sg fg.
have h : sum (fun i => \Tr (B i \o f i)) <= sum (fun i => \Tr (B i \o g i)).
  apply: summable_sum_le.
- exact: bounded_trace_summable bb pf sf.
- exact: bounded_trace_summable bb pg sg.
- move => i;
    rewrite !(lftraceC (B i));
    exact: (lef_psdtr _ _ (fg i) (B i) (pb i)).
  by move: h;
    rewrite lecE/= => /andP[_].
Qed.

Lemma reward_add (f g : I -> 'End(H)) :
  bounded (embed B) ->
  (forall i, f i \is psdlf) -> (forall i, g i \is psdlf) ->
  summable f -> summable g ->
  reward (fun i => f i + g i) = reward f + reward g.
Proof.
move => bb pf pg sf sg;
  rewrite /reward.
have et : (fun i => \Tr (B i \o (f i + g i))) =
  (Summable.build (bounded_trace_summable bb pf sf) +
    Summable.build (bounded_trace_summable bb pg sg)).
  by apply/funext => i;
  rewrite summableE comp_lfunDr linearD.
by rewrite et summable_sumD raddfD.
Qed.

Lemma reward_mass_bound (g : I -> 'End(H)) (L : R) :
  bounded (embed B) ->
  (forall i, B i ⊑ L%:C *: \1) ->
  (forall i, g i \is psdlf) -> summable g ->
  reward g <= L * raw_mass g.
Proof.
move => bb ub pg sg.
have st := trace_summable sg.
have trsc : summable (fun i => L%:C * \Tr (g i)).
  exact: (@summable_funZ I C [the normedModType C of C] L%:C _ st).
have h : sum (fun i => \Tr (B i \o g i)) <=
    sum (fun i => L%:C * \Tr (g i)).
  apply: summable_sum_le;
  [exact: bounded_trace_summable bb pg sg|exact: trsc|].
  move => i;
  have h := lef_psdtr _ _ (ub i) (g i) (pg i).
  by move: h;
  rewrite - comp_lfunZl linearZ/= comp_lfun1l.
have ez : sum (fun i => L%:C * \Tr (g i)) =
    L%:C * (raw_mass g)%:C.
  change (sum (L%:C *: Summable.build st) = L%:C * (raw_mass g)%:C).
  by rewrite summable_sumZ raw_trace_complex.
move: h;
  rewrite ez - rmorphM lecE/= => /andP[_].
by [].
Qed.

Lemma reward_mask_split (g : I -> 'End(H)) (p : I -> bool) :
  bounded (embed B) ->
  (forall i, g i \is psdlf) -> summable g ->
  reward g = reward (mask p g) + reward (mask (fun i => ~~p i) g).
Proof.
move => bb pg sg;
  rewrite - (reward_add bb (mask_positive p pg)
  (mask_positive (fun i => ~~p i) pg) (mask_summable p sg)
  (mask_summable (fun i => ~~p i) sg)).
congr reward;
  apply/funext => i;
  by rewrite /mask;
  case: (p i);
  rewrite ?add0r ?addr0.
Qed.

End Reward.

Lemma raw_mass_mono_summable (I : countType) (H : chsType)
  (f g : I -> 'End(H)) :
  summable f -> summable g -> state_le f g ->
  raw_mass f <= raw_mass g.
Proof.
move => sf sg fg.
have h : sum (fun i => \Tr(f i)) <= sum (fun i => \Tr(g i)).
  apply: summable_sum_le;
  [exact: trace_summable sf|exact: trace_summable sg|].
  by move => i;
  apply: lef_trlf;
  exact: fg.
by move: h;
  rewrite lecE/= => /andP[_].
Qed.

Section RectangleExtension.
Context {I J : countType} {H K : chsType}.
Local Notation HK := (@default_tchsType H K).
Variable (Si : {fset I}) (Sj : {fset J}).
Definition extend_rectangle (g : Si * Sj -> 'End(HK)) (ij : I * J) : 'End(HK) :=
  match insub ij.1, insub ij.2 with Some i, Some j => g (i, j) | _, _ => 0 end.
Lemma extend_rectangleE (g : Si * Sj -> 'End(HK)) (i : Si) (j : Sj) :
  extend_rectangle g (val i, val j) = g (i, j).
Proof.
by rewrite /extend_rectangle !valK.
Qed.
Lemma extend_rectangle_out (g : Si * Sj -> 'End(HK)) (ij : I * J) :
  ij \notin (Si `*` Sj)%fset -> extend_rectangle g ij = 0.
Proof.
rewrite in_fsetM negb_and => /orP[ni|nj];
  rewrite /extend_rectangle.
- case: insubP => [i ii eqi|ni']//;
    by move: ni;
    rewrite - eqi (valP i).
- case: insubP => [i ii eqi|ni']//;
    case: insubP => [j jj eqj|nj']//.
  by move: nj;
    rewrite - eqj (valP j).
Qed.
Lemma extend_rectangle_summable (g : Si * Sj -> 'End(HK)) : summable (extend_rectangle g).
Proof.
apply: fin_suppf_summable.
apply: (sub_finite_set (B := [set` (Si `*` Sj)%fset]));
  last exact: finite_fset.
move => ij hij;
  case: (boolP (ij \in (Si `*` Sj)%fset)) => // nij.
move: hij;
  by rewrite /suppf /= (extend_rectangle_out _ nij) eqxx.
Qed.
Lemma extend_rectangle_positive (g : Si * Sj -> 'End(HK)) :
  (forall ij, g ij \is psdlf) -> forall ij, extend_rectangle g ij \is psdlf.
Proof.
move => pg [i j];
  rewrite /extend_rectangle/=.
case: (insub i : option Si) => [ii|];
  case: (insub j : option Sj) => [jj|].
- exact: pg.
- exact: is_psdlf.
- exact: is_psdlf.
- exact: is_psdlf.
Qed.
Lemma extend_rectangle_left (g : Si * Sj -> 'End(HK)) (i : Si) :
  marginal_left (extend_rectangle g) (val i) =
  \sum_j trace_right (g (i, j)).
Proof.
rewrite /marginal_left.
have e : (fun j => trace_right (extend_rectangle g (val i, j))) =
    extend_finite (fun j => trace_right (g (i, j))).
  apply/funext => j;
  rewrite /extend_rectangle /extend_finite/= valK.
  by case: (insub j : option Sj) => [jj|]//;
  rewrite linear0.
by rewrite e extend_finite_sum.
Qed.
Lemma extend_rectangle_right (g : Si * Sj -> 'End(HK)) (j : Sj) :
  marginal_right (extend_rectangle g) (val j) =
  \sum_i trace_left (g (i, j)).
Proof.
rewrite /marginal_right.
have e : (fun i => trace_left (extend_rectangle g (i, val j))) =
    extend_finite (fun i => trace_left (g (i, j))).
  apply/funext => i;
  rewrite /extend_rectangle /extend_finite/= valK.
  by case: (insub i : option Si) => [ii|]//;
  rewrite linear0.
by rewrite e extend_finite_sum.
Qed.

Lemma rectangle_packing (d : I -> 'End(H)) (e : J -> 'End(K))
  (g : Si * Sj -> 'End(HK)) :
  state_wf d -> state_wf e ->
  (forall ij, g ij \is psdlf) ->
  (forall i, (\sum_j trace_right (g (i, j))) ⊑ d (val i)) ->
  (forall j, (\sum_i trace_left (g (i, j))) ⊑ e (val j)) ->
  state_wf (extend_rectangle g) /\
  state_le (marginal_left (extend_rectangle g)) d /\
  state_le (marginal_right (extend_rectangle g)) e.
Proof.
move => wd we pg rows cols.
have pext := extend_rectangle_positive pg.
have sext := extend_rectangle_summable g.
have ml : state_le (marginal_left (extend_rectangle g)) d.
  move => i;
  case: (insubP Si i) => [ii pii eqi|ni].
- by rewrite - eqi extend_rectangle_left;
    exact: rows.
- rewrite /marginal_left.
    have z : (fun j => trace_right (extend_rectangle g (i, j))) = fun => 0.
      apply/funext => j;
      rewrite extend_rectangle_out ?linear0// in_fsetM negb_and ni.
      by [].
    by rewrite z summable_sum_cst0 - psdlfE;
    exact: wd.1.
  have mr : state_le (marginal_right (extend_rectangle g)) e.
  move => j;
    case: (insubP Sj j) => [jj pjj eqj|nj].
- by rewrite - eqj extend_rectangle_right;
    exact: cols.
- rewrite /marginal_right.
    have z : (fun i => trace_left (extend_rectangle g (i, j))) = fun => 0.
      apply/funext => i;
      rewrite extend_rectangle_out ?linear0// in_fsetM negb_and nj orbT.
      by [].
    by rewrite z summable_sum_cst0 - psdlfE;
    exact: we.1.
  split;
    last by split.
  split => //;
    split => //.
  rewrite - (left_marginal_mass pext sext).
  apply: (le_trans _ wd.2.2).
  exact: raw_mass_mono_summable (left_marginal_summable pext sext) wd.2.1 ml.
Qed.

Lemma rectangle_reward (B : I * J -> 'End(HK)) (g : Si * Sj -> 'End(HK)) :
  bounded (embed B) ->
  (forall ij, g ij \is psdlf) ->
  reward B (extend_rectangle g) =
  \sum_ij Re (\Tr (B (val ij.1, val ij.2) \o g ij)).
Proof.
move => bb pg;
  rewrite /reward.
have st := bounded_trace_summable bb (extend_rectangle_positive pg) (extend_rectangle_summable g).
rewrite (sum_curry st).
have e : (fun i => sum (fun j => \Tr (B (i, j) \o extend_rectangle g (i, j)))) =
    extend_finite (fun i => \sum_j \Tr (B (val i, val j) \o g (i, j))).
  apply/funext => i;
  rewrite /extend_finite;
  case: (insubP Si i) => [ii pii eqi|ni].
- rewrite - eqi.
    have e : (fun j => \Tr (B (val ii, j) \o extend_rectangle g (val ii, j))) =
        extend_finite (fun j => \Tr (B (val ii, val j) \o g (ii, j))).
      apply/funext => j;
      rewrite /extend_finite /extend_rectangle/= valK.
      case: (insubP Sj j) => [jj pjj eqj|nj].
- by rewrite eqj.
- by rewrite comp_lfun0r linear0.
    by rewrite e extend_finite_sum.
- have e : (fun j => \Tr (B (i, j) \o extend_rectangle g (i, j))) = fun => 0.
      apply/funext => j;
      rewrite extend_rectangle_out ?comp_lfun0r ?linear0//.
      by rewrite in_fsetM negb_and ni.
    by rewrite e summable_sum_cst0.
  rewrite e extend_finite_sum raddf_sum/= pair_bigV/=.
  by apply: eq_bigr => i _;
    rewrite raddf_sum.
Qed.

Lemma finite_packing_reward_lt (B : I * J -> 'End(HK))
  (d : I -> 'End(H)) (e : J -> 'End(K)) (a : R) :
  state_wf d -> state_wf e ->
  raw_mass d = raw_mass e ->
  bounded (embed B) ->
  (forall ij, B ij \is psdlf) ->
  (forall h, exact_coupling d e h -> reward B h < a) ->
  forall g : Si * Sj -> 'End(HK), (forall ij, g ij \is psdlf) ->
  (forall i, (\sum_j trace_right (g (i, j))) ⊑ d (val i)) ->
  (forall j, (\sum_i trace_left (g (i, j))) ⊑ e (val j)) ->
  (\sum_ij Re (\Tr (B (val ij.1, val ij.2) \o g ij))) < a.
Proof.
move => wd we meq bb pb ha g pg rows cols.
have [wg [ml mr]] := rectangle_packing wd we pg rows cols.
have [h [eh gh]] := packing_completion wd we meq wg ml mr.
rewrite - (rectangle_reward bb pg).
apply: (le_lt_trans _ (ha h eh)).
exact: reward_mono bb pb wg.1 eh.2.2.1.1 wg.2.1 eh.2.2.1.2.1 gh.
Qed.
End RectangleExtension.

Section RewardTruncation.
Context {I J : countType} {H K : chsType}.
Local Notation HK := (@default_tchsType H K).
Variable (B : I * J -> 'End(HK)).

Lemma reward_rectangle_tail (d : I -> 'End(H)) (e : J -> 'End(K))
  (g : I * J -> 'End(HK)) (L : R) (Si : {fset I}) (Sj : {fset J}) :
  state_wf d -> state_wf e ->
  state_wf g ->
  state_le (marginal_left g) d ->
  state_le (marginal_right g) e ->
  bounded (embed B) ->
  (forall ij, B ij \is psdlf) -> 0 <= L ->
  (forall ij, B ij ⊑ L%:C *: \1) ->
  reward B g - reward B (mask (fun ij => ij \in (Si `*` Sj)%fset) g) <=
  L * (Re (sum (fun i => if i \in Si then 0 else `|d i|)) +
  Re (sum (fun j => if j \in Sj then 0 else `|e j|))).
Proof.
move => wd we wg ml mr bb pb l0 ub.
rewrite (reward_mask_split (fun ij => ij \in (Si `*` Sj)%fset) bb wg.1 wg.2.1) addrC addKr.
apply: (le_trans (reward_mass_bound bb ub
  (mask_positive (fun ij => ij \notin (Si `*` Sj)%fset) wg.1)
  (mask_summable _ wg.2.1))).
apply: ler_wpM2l => //.
have fg := marginals_finite_dominated wg ml mr.
have h := @finite_dominated_tail_rect I J H K d e wd we g fg Si Sj.
have eqtail : sum (fun ij => if ij \in (Si `*` Sj)%fset then 0 else `|g ij|) =
  (raw_mass (mask (fun ij => ij \notin (Si `*` Sj)%fset) g))%:C.
  rewrite - (mask_trace_norm (fun ij => ij \notin (Si `*` Sj)%fset) wg).
  apply: eq_sum => ij;
  by case: (ij \in (Si `*` Sj)%fset).
move: h;
  rewrite eqtail lecE/= => /andP[_].
by rewrite raddfD.
Qed.
End RewardTruncation.

(* CountablePackingCertificate *)

Section FiniteObservable.
Context {I : countType} {H : chsType}.
Variable (S : {fset I}).
Definition finite_observable (Y : S -> 'End(H)) (L : R) (i : I) : 'End(H) :=
  match insub i with Some j => Y j | None => L%:C *: \1 end.
Lemma finite_observableE (Y : S -> 'End(H)) (L : R) (i : S) :
  finite_observable Y L (val i) = Y i.
Proof.
by rewrite /finite_observable valK.
Qed.
Lemma finite_observable_out (Y : S -> 'End(H)) (L : R) (i : I) :
  i \notin S -> finite_observable Y L i = L%:C *: \1.
Proof.
move => ni;
  rewrite /finite_observable;
  case: insubP => [j ji e|nj]//.
by move: ni;
  rewrite - e (valP j).
Qed.
Lemma finite_observable_positive (Y : S -> 'End(H)) (L : R) :
  (forall i, Y i \is psdlf) -> 0 <= L -> forall i, finite_observable Y L i \is psdlf.
Proof.
move => py l0 i;
  rewrite /finite_observable;
  case: insub => [j|];
  first exact: py.
apply: psdlfZ;
  [by rewrite lecR|exact: is_psdlf].
Qed.
Lemma finite_observable_bounded (Y : S -> 'End(H)) (L : R) :
  (forall i, Y i \is psdlf) -> 0 <= L ->
  bounded (embed (finite_observable Y L)).
Proof.
move => py l0;
  have po := finite_observable_positive py l0.
pose M := L + \sum_i Re (\Op|Y i|).
have pn i : 0 <= Re (\Op|Y i|).
  have h := opfnorm_ge0 (Y i);
  by move: h;
  rewrite lecE/= => /andP[_].
have pM : 0 <= M by rewrite /M addr_ge0// sumr_ge0.
have LM : L <= M by rewrite /M lerDl sumr_ge0.
have nM i : Re (\Op|Y i|) <= M.
  apply: (le_trans (y := \sum_j Re (\Op|Y j|))).
- by rewrite (bigD1 i)//= lerDl sumr_ge0.
- by rewrite /M lerDr.
  split.
- move => i;
    split;
    [exact: psdlf_herm (po i)|by []].
- exists M;
    split => // i;
    split.
  + apply: (le_trans (y := (0 : 'End(H))));
      last by rewrite - psdlfE;
      exact: po.
    rewrite scaleNr - oppr0 levN2 - psdlfE.
    apply: psdlfZ;
      [by rewrite lecR|exact: is_psdlf].
  + change (finite_observable Y L i ⊑ M%:C *: (\1 : 'End(H))).
    rewrite /finite_observable;
      case: (insub i : option S) => [j|].
    * have hb : Y j ⊑ \Op|Y j| *: \1 := hermlf_ub 0 (psdlf_herm (py j)).
      apply: (le_trans hb).
      rewrite - (RRe_real (opfnorm_real (Y j))) lefE - scalerBl.
      apply: psdlfZ;
        [by rewrite subr_ge0 lecR; exact: nM|exact: is_psdlf].
    * rewrite lefE - scalerBl;
        apply: psdlfZ.
- by rewrite subr_ge0 lecR;
    exact: LM.
- exact: is_psdlf.
Qed.

Lemma finite_observable_reward (Y : S -> 'End(H)) (L : R) (d : I -> 'End(H)) :
  (forall i, d i \is psdlf) -> summable d ->
  reward (finite_observable Y L) d =
  (\sum_i Re (\Tr(Y i \o d (val i)))) +
  L * raw_mass (mask (fun i => i \notin S) d).
Proof.
move => pd sd.
pose fh := extend_finite (fun i : S => \Tr(Y i \o d (val i))).
pose ft := fun i => L%:C * \Tr(mask (fun i => i \notin S) d i).
have sh : summable fh := extend_finite_summable _.
have st0 := trace_summable (mask_summable (fun i => i \notin S) sd).
have st : summable ft := @summable_funZ I C [the normedModType C of C] L%:C _ st0.
have e : (fun i => \Tr(finite_observable Y L i \o d i)) =
    (Summable.build sh + Summable.build st).
  apply/funext => i;
  change (\Tr(finite_observable Y L i \o d i) = fh i + ft i).
  rewrite /fh /ft /extend_finite /finite_observable.
  case: (insubP S i) => [j ji eqi|ni].
- by rewrite - eqi /mask (valP j) /= linear0/= mulr0 addr0.
- rewrite /mask ni /= - comp_lfunZl linearZ/= comp_lfun1l add0r.
    by [].
  rewrite /reward e summable_sumD raddfD.
  change (Re (sum fh) + Re (sum ft) =
  (\sum_i Re (\Tr(Y i \o d (val i)))) +
  L * raw_mass (mask (fun i => i \notin S) d)).
  have eh : Re (sum fh) = \sum_i Re (\Tr(Y i \o d (val i))).
  by rewrite /fh extend_finite_sum raddf_sum.
  rewrite eh.
  suff et : sum ft = (L * raw_mass (mask (fun i => i \notin S) d))%:C by rewrite et.
  rewrite /ft rmorphM.
  change (sum (L%:C *: Summable.build st0) = L%:C * (raw_mass (mask (fun i => i \notin S) d))%:C).
  rewrite summable_sumZ.
  have tr := raw_trace_complex (mask_positive (fun i => i \notin S) pd)
  (mask_summable (fun i => i \notin S) sd).
  change (L%:C * sum (fun i => \Tr(mask (fun i => i \notin S) d i)) =
  L%:C * (raw_mass (mask (fun i => i \notin S) d))%:C).
  by rewrite tr.
Qed.
End FiniteObservable.

Section RectangleCertificate.
Context {I J : countType} {H K : chsType}.
Local Notation HK := (@default_tchsType H K).
Variables (Si : {fset I}) (Sj : {fset J}).
Lemma rectangle_cover (B : I * J -> 'End(HK)) (Y : Si -> 'End(H))
  (Z : Sj -> 'End(K)) (L : R) :
  (forall i, Y i \is psdlf) -> (forall j, Z j \is psdlf) -> 0 <= L ->
  (forall ij, B ij ⊑ L%:C *: \1) ->
  (forall ij : Si * Sj, B (val ij.1, val ij.2) ⊑
  tensor_op (Y ij.1) \1 + tensor_op \1 (Z ij.2)) ->
  forall ij, B ij ⊑
  tensor_op (finite_observable Y L ij.1) \1 +
  tensor_op \1 (finite_observable Z L ij.2).
Proof.
move => py pz l0 ub cover [i j].
case: (insubP Si i) => [ii pii eqi|ni];
  case: (insubP Sj j) => [jj pjj eqj|nj].
- rewrite - eqi - eqj !finite_observableE.
  exact: (cover (ii, jj)).
- rewrite - eqi finite_observableE (finite_observable_out _ _ nj) tenfZr tenf11.
  apply: (le_trans (ub _));
    rewrite levDr - psdlfE.
  apply: tenf_psd;
    [exact: py|exact: is_psdlf].
- rewrite - eqj finite_observableE (finite_observable_out _ _ ni) tenfZl tenf11.
  apply: (le_trans (ub _));
    rewrite levDl - psdlfE.
  apply: tenf_psd;
    [exact: is_psdlf|exact: pz].
- rewrite !finite_observable_out// tenfZl tenfZr tenf11.
  apply: (le_trans (ub _));
    rewrite levDl - psdlfE.
  apply: psdlfZ;
    [by rewrite lecR|exact: is_psdlf].
Qed.

Lemma countable_rectangle_certificate : finite_packing_certificate_statement ->
  forall (B : I * J -> 'End(HK)) (d : I -> 'End(H)) (e : J -> 'End(K)) (L a : R),
  state_wf d -> state_wf e ->
  raw_mass d = raw_mass e ->
  bounded (embed B) ->
  (forall ij, B ij \is psdlf) -> 0 <= L ->
  (forall ij, B ij ⊑ L%:C *: \1) ->
  (forall h, exact_coupling d e h -> reward B h < a) ->
  exists (Y : I -> 'End(H)) (Z : J -> 'End(K)),
  bounded (embed Y) /\
  bounded (embed Z) /\
  (forall i, Y i \is psdlf) /\ (forall j, Z j \is psdlf) /\
  (forall ij, B ij ⊑ tensor_op (Y ij.1) \1 + tensor_op \1 (Z ij.2)) /\
  reward Y d + reward Z e < a + L *
  (raw_mass (mask (fun i => i \notin Si) d) +
  raw_mass (mask (fun j => j \notin Sj) e)).
Proof.
move => finite B d e L a wd we meq bb pb l0 ub ha.
have hfinite := @finite [the finType of (Si : Type)] [the finType of (Sj : Type)] H K
  (fun i => d (val i)) (fun j => e (val j)) (fun ij => B (val ij.1, val ij.2)) a
  (fun i => wd.1(val i)) (fun j => we.1(val j)) (fun ij => pb (val ij.1, val ij.2)).
have hp : forall g : Si * Sj -> 'End(HK),
    (forall ij, g ij \is psdlf) ->
    (forall i, (\sum_j trace_right (g (i, j))) ⊑ d (val i)) ->
    (forall j, (\sum_i trace_left (g (i, j))) ⊑ e (val j)) ->
    (\sum_ij Re (\Tr(B (val ij.1, val ij.2) \o g ij))) < a.
  exact: finite_packing_reward_lt wd we meq bb pb ha.
have [Y [Z [py [pz [cover cost]]]]] := hfinite hp.
exists (finite_observable Y L), (finite_observable Z L).
split;
  first exact: finite_observable_bounded py l0.
split;
  first exact: finite_observable_bounded pz l0.
split;
  first exact: finite_observable_positive py l0.
split;
  first exact: finite_observable_positive pz l0.
split;
  first exact: rectangle_cover py pz l0 ub cover.
rewrite (finite_observable_reward _ _ wd.1 wd.2.1)
  (finite_observable_reward _ _ we.1 we.2.1) mulrDr addrACA ltrD2r.
exact: cost.
Qed.
End RectangleCertificate.

Lemma marginal_tails_small (I J : countType) (H K : chsType)
  (d : I -> 'End(H)) (e : J -> 'End(K)) (L eps : R) :
  state_wf d -> state_wf e ->
  0 <= L -> 0 < eps ->
  exists (Si : {fset I}) (Sj : {fset J}),
  L * (raw_mass (mask (fun i => i \notin Si) d) +
  raw_mass (mask (fun j => j \notin Sj) e)) < eps.
Proof.
move => wd we l0 ep;
  case: (eqVneq L 0) => [ -> |ln0].
- exists fset0, fset0;
    by rewrite mul0r.
- have lp : 0 < L by rewrite lt_def ln0 l0.
  have ep2 : 0 < eps / (L * 2) by rewrite divr_gt0// mulr_gt0// ltr0n.
  have epc : (0 : C) < (eps/(L * 2))%:C by rewrite ltcR.
  have [Si sd] := summable_tail_small wd.2.1 epc.
  have [Sj se] := summable_tail_small we.2.1 epc.
  exists Si, Sj.
  have td := mask_trace_norm (fun i => i \notin Si) wd.
  have te := mask_trace_norm (fun j => j \notin Sj) we.
  have ed : sum (fun i => if i \in Si then 0 else `|d i|) =
      (raw_mass (mask (fun i => i \notin Si) d))%:C.
    rewrite - td;
    apply: eq_sum => i;
    by case: (i \in Si).
  have ee : sum (fun j => if j \in Sj then 0 else `|e j|) =
      (raw_mass (mask (fun j => j \notin Sj) e))%:C.
    rewrite - te;
    apply: eq_sum => j;
    by case: (j \in Sj).
  have hd : raw_mass (mask (fun i => i \notin Si) d) < eps/(L * 2).
    by move: sd;
    rewrite ed ltcR.
  have he : raw_mass (mask (fun j => j \notin Sj) e) < eps/(L * 2).
    by move: se;
    rewrite ee ltcR.
  have h := ltrD hd he.
  have er : eps/(L * 2) + eps/(L * 2) = eps/L.
    by rewrite invfM !mulrA - splitr.
  rewrite er in h.
  have h' : L * (raw_mass (mask (fun i => i \notin Si) d) +
      raw_mass (mask (fun j => j \notin Sj) e)) < L * (eps/L).
    by rewrite ltr_pM2l.
  by move: h';
    rewrite [L * (eps/L)]mulrC divfK.
Qed.

Lemma countable_reward_certificate : finite_packing_certificate_statement ->
  forall (I J : countType) (H K : chsType)
  (B : I * J -> 'End(tensor_space H K))
  (d : I -> 'End(H)) (e : J -> 'End(K)) (L a eps : R),
  state_wf d -> state_wf e ->
  raw_mass d = raw_mass e ->
  bounded (embed B) ->
  (forall ij, B ij \is psdlf) -> 0 <= L ->
  (forall ij, B ij ⊑ L%:C *: \1) -> 0 < eps ->
  (forall h, exact_coupling d e h -> reward B h < a) ->
  exists (Y : I -> 'End(H)) (Z : J -> 'End(K)),
  bounded (embed Y) /\
  bounded (embed Z) /\
  (forall i, Y i \is psdlf) /\ (forall j, Z j \is psdlf) /\
  (forall ij, B ij ⊑ tensor_op (Y ij.1) \1 + tensor_op \1 (Z ij.2)) /\
  reward Y d + reward Z e < a + eps.
Proof.
move => finite I J H K B d e L a eps wd we meq bb pb l0 ub ep ha.
have [Si [Sj tails]] := marginal_tails_small wd we l0 ep.
have [Y [Z [bY [bZ [py [pz [cover cost]]]]]]] :=
  @countable_rectangle_certificate I J H K Si Sj finite B d e L a wd we meq bb pb l0 ub ha.
exists Y, Z;
  split => //;
  split => //;
  split => //;
  split => //;
  split => //.
apply: (lt_trans cost);
  by rewrite ltrD2l.
Qed.

(* RewardAffine *)

Lemma affine_observable_bounded (I : countType) (H : chsType)
  (Y : I -> 'End(H)) (r : R) :
  bounded (embed Y) ->
  bounded (embed (fun i => r%:C *: \1 - Y i)).
Proof.
move => [hy [M [m0 bounds]]];
  split.
- move => i;
    split;
    last by [].
  apply: hermlfD.
  + by apply/hermlfP;
      rewrite adjfZ adjf1 conj_Creal//;
      apply/complex_realP;
      exists r.
  + by rewrite hermlfN;
      exact: (hy i).1.
- exists (`|r| + M);
    split;
    first by rewrite addr_ge0// normr_ge0.
  move => i.
  have rl : - `|r| <= r := lerNnormlW (lexx `|r|).
  have ru : r <= `|r| := ler_norm r.
  have yl : - (M%:C : C) *: (\1 : 'End(H)) ⊑ - Y i.
    by rewrite scaleNr levN2;
    exact: (bounds i).2.
  have yu : - Y i ⊑ M%:C *: (\1 : 'End(H)).
    have h := (bounds i).1.
    by move: h;
    rewrite scaleNr - levN2 opprK.
  have low := levD (@scalar_identity_mono H _ _ rl) yl.
  have high := levD (@scalar_identity_mono H _ _ ru) yu.
  split.
  + move: low;
      by rewrite - scalerDl !rmorphN - opprD - rmorphD.
  + move: high;
      by rewrite - scalerDl - rmorphD.
Qed.

Lemma reward_observable_difference (I : countType) (H : chsType)
  (A B : I -> 'End(H)) (g : I -> 'End(H)) :
  bounded (embed A) ->
  bounded (embed B) ->
  (forall i, g i \is psdlf) -> summable g ->
  reward (fun i => A i - B i) g = reward A g - reward B g.
Proof.
move => ba bb pg sg;
  rewrite /reward.
have e : (fun i => \Tr((A i - B i) \o g i)) =
  (Summable.build (bounded_trace_summable ba pg sg) -
    Summable.build (bounded_trace_summable bb pg sg)).
  by apply/funext => i;
  rewrite summableE comp_lfunDl comp_lfunNl linearB.
by rewrite e summable_sumB raddfB.
Qed.

Lemma reward_constant (I : countType) (H : chsType) (r : R)
  (g : I -> 'End(H)) : summable g ->
  reward (fun _ => r%:C *: (\1 : 'End(H))) g = r * raw_mass g.
Proof.
move => sg;
  have st := trace_summable sg;
  rewrite /reward.
have e : (fun i => \Tr((r%:C *: (\1 : 'End(H))) \o g i)) = r%:C *: Summable.build st.
  by apply/funext => i;
  rewrite summableE - comp_lfunZl linearZ/= comp_lfun1l.
rewrite e summable_sumZ.
change (Re (r%:C * sum (fun i => \Tr(g i))) = r * raw_mass g).
rewrite /raw_mass;
  case: (sum (fun i => \Tr(g i))) => x y /=.
by rewrite mul0r subr0.
Qed.

Lemma constant_observable_bounded (I : countType) (H : chsType) (r : R) :
  bounded (embed (fun _ : I => r%:C *: (\1 : 'End(H)))).
Proof.
split.
- move => i;
    split;
    last by [].
  by apply/hermlfP;
    rewrite adjfZ adjf1 conj_Creal//;
    apply/complex_realP;
    exists r.
- exists `|r|;
    split;
    first exact: normr_ge0.
  move => i;
    change ( - ( (`|r|)%:C : C) *: (\1 : 'End(H)) ⊑ r%:C *: \1 /\
    r%:C *: (\1 : 'End(H)) ⊑ (`|r|)%:C *: \1).
  split.
  + rewrite - rmorphN;
      exact: (@scalar_identity_mono H _ _ (lerNnormlW (lexx `|r|))).
  + exact: (@scalar_identity_mono H _ _ (ler_norm r)).
Qed.
Lemma reward_affine (I : countType) (H : chsType) (Y : I -> 'End(H))
  (r : R) (g : I -> 'End(H)) :
  bounded (embed Y) ->
  (forall i, g i \is psdlf) -> summable g ->
  reward (fun i => r%:C *: \1 - Y i) g = r * raw_mass g - reward Y g.
Proof.
move => bY pg sg;
  rewrite (reward_observable_difference (constant_observable_bounded I H r) bY pg sg).
by rewrite reward_constant.
Qed.

(* BoundedTransportDuality *)

Lemma bounded_cost_certificate : finite_packing_certificate_statement ->
  forall (I J : countType) (H K : chsType)
  (Q : I * J -> 'End(tensor_space H K))
  (d : I -> 'End(H)) (e : J -> 'End(K)) (M a eps : R),
  normalized d -> normalized e ->
  bounded (embed Q) -> 0 <= M ->
  (forall ij, - (M%:C : C) *: \1 ⊑ Q ij /\ Q ij ⊑ M%:C *: \1) -> 0 < eps ->
  (forall h, exact_coupling d e h -> a < reward Q h) ->
  exists (Y : I -> 'End(H)) (Z : J -> 'End(K)),
  bounded (embed Y) /\
  bounded (embed Z) /\
  (forall ij, tensor_op (Y ij.1) \1 + tensor_op \1 (Z ij.2) ⊑ Q ij) /\
  a - eps < reward Y d + reward Z e.
Proof.
move => finite I J H K Q d e M a eps nd ne bq m0 qb ep ha.
pose B := fun ij => M%:C *: (\1 : 'End(tensor_space H K)) - Q ij.
have bb : bounded (embed B) := affine_observable_bounded M bq.
have pb : forall ij, B ij \is psdlf.
  by move => ij;
  rewrite /B - lefE;
  exact: (qb ij).2.
have ub : forall ij, B ij ⊑ (M + M)%:C *: \1.
  move => ij;
  rewrite /B rmorphD scalerDl levD2l.
  have h := (qb ij).1.
  by move: h;
  rewrite scaleNr - levN2 opprK.
have meq : raw_mass d = raw_mass e by rewrite nd.2 ne.2.
have rbound h (eh : exact_coupling d e h) : reward B h < M - a.
  have [ml _] := marginals_mass_statement eh.2.2.1.
  have mh : raw_mass h = 1 by rewrite - ml eh.2.2.2.1 nd.2.
  rewrite /B (reward_affine M bq eh.2.2.1.1 eh.2.2.1.2.1) mh mulr1.
  by rewrite ltrD2l ltrN2;
  exact: ha h eh.
have [Y [Z [bY [bZ [py [pz [cover cost]]]]]]] :=
  @countable_reward_certificate finite I J H K B d e (M + M) (M - a) eps
    nd.1 ne.1 meq bb pb (addr_ge0 m0 m0) ub ep rbound.
exists (fun i => M%:C *: \1 - Y i), (fun j => 0%:C *: \1 - Z j).
split;
  first exact: affine_observable_bounded M bY.
split;
  first exact: affine_observable_bounded 0 bZ.
split.
- move => ij;
    have h := cover ij.
  have hd : M%:C *: (\1 : 'End(tensor_space H K)) -
      (tensor_op (Y ij.1) \1 + tensor_op \1 (Z ij.2)) ⊑ Q ij.
    move: h;
    rewrite /B !levBlDr addrC;
    exact.
  rewrite tenfBl tenfBr tenfZl tenfZr !tenf11 scale0r sub0r.
  by move: hd;
    rewrite opprD addrA.
- rewrite (reward_affine M bY nd.1.1 nd.1.2.1)
    (reward_affine 0 bZ ne.1.1 ne.1.2.1) nd.2 mulr1 mul0r sub0r - addrA - opprD.
  have er : M - a + eps = M - (a - eps) by ring.
  rewrite ltrBrDl.
  by move: cost;
    rewrite er ltrBrDr.
Qed.

(* TransportDuality *)

Lemma bounded_embed_representation (I : countType) (H : chsType)
  (P : assertion I H) :
  bounded P ->
  P = embed (fun i => finite_part (P i)).
Proof.
move => bp;
  apply/funext => i.
have di : domain (P i) = (\1 : 'FP(H)).
  apply/val_inj;
  exact: (bp.1 i).2.
change (P i = ((\1 : 'FP(H)), finite_part (P i))).
rewrite - di;
  by case: (P i).
Qed.

Section GenericDuality.
Context {I J : countType} {H K : chsType}.
Local Notation HK := (@default_tchsType H K).
Definition dual_values (P : assertion (I * J)%type HK)
  (d : I -> 'End(H)) (e : J -> 'End(K)) : set (\bar R) :=
  [set v | exists A B,
  (bounded (embed A) /\
  bounded (embed B) /\
  le (embed (raw_split A B)) P) /\
  v = (expect (embed A) d +
  expect (embed B) e)%E].

Lemma raw_split_expect (A : I -> 'End(H)) (B : J -> 'End(K))
  (g : I * J -> 'End(HK)) :
  bounded (embed A) ->
  bounded (embed B) -> state_wf g ->
  expect (embed (raw_split A B)) g =
  (expect (embed A) (marginal_left g) +
  expect (embed B) (marginal_right g))%E.
Proof.
move => ba bb wg;
  have [wl wr] := marginals_wf_statement wg.
rewrite (bounded_expect_statement (split_bounded ba bb) wg) (bounded_expect_statement ba wl)
  (bounded_expect_statement bb wr) - EFinD;
  congr EFin.
by rewrite (split_trace_pairing ba bb wg) raddfD.
Qed.

Lemma transport_weak_duality (P : assertion (I * J)%type HK)
  (d : I -> 'End(H)) (e : J -> 'End(K)) :
  admissible P ->
  (ereal_sup (dual_values P d e) <= transport P d e)%E.
Proof.
move => ap;
  apply/ereal_supP => v [A [B [[ba [bb ord]] -> ]]].
apply/ereal_infP => w [g [eg -> ]].
have h := expect_mono_statement (admissible_bounded_statement (split_bounded ba bb)) ap eg.2.2.1 ord.
by rewrite (raw_split_expect ba bb eg.2.2.1) eg.2.2.2.1 eg.2.2.2.2 in h.
Qed.

Lemma bounded_transport_duality : finite_packing_certificate_statement ->
  forall (P : assertion (I * J)%type HK)
  (d : I -> 'End(H)) (e : J -> 'End(K)),
  bounded P -> normalized d -> normalized e ->
  transport P d e = ereal_sup (dual_values P d e).
Proof.
move => finite P d e bp nd ne.
have ap := admissible_bounded_statement bp.
apply/eqP;
  rewrite eq_le (transport_weak_duality d e ap) andbT.
have meq : raw_mass d = raw_mass e by rewrite nd.2 ne.2.
have [h [eh th]] := transport_attained_statement ap nd.1 ne.1 meq.
pose Q := fun ij => finite_part (P ij).
have rep : P = embed Q := bounded_embed_representation bp.
have bq : bounded (embed Q) by rewrite - rep.
have [herm [M [m0 qb]]] := bq.
have Et : transport P d e = (reward Q h)%:E.
  by rewrite - th rep (bounded_expect_statement bq eh.2.2.1).
rewrite Et;
  apply/lee_subgt0Pr => eps ep.
pose a := reward Q h - eps/2.
have e2 : 0 < eps/2 by rewrite divr_gt0// ltr0n.
have lower k (ek : exact_coupling d e k) : a < reward Q k.
  have hmin : ((reward Q h)%:E <= (reward Q k)%:E)%E.
    rewrite - Et;
    apply: ereal_inf_lbound;
    exists k;
    split => //.
    by rewrite rep (bounded_expect_statement bq ek.2.2.1).
  rewrite lee_fin in hmin.
  apply: (lt_le_trans _ hmin);
  by rewrite /a ltrBlDr ltrDl e2.
have [A [B [ba [bb [cover cost]]]]] :=
  @bounded_cost_certificate finite I J H K Q d e M a (eps/2) nd ne bq m0 qb e2 lower.
apply: le_ereal_sup_tmp;
  exists (expect (embed A) d +
  expect (embed B) e)%E.
- exists A, B;
    split;
    last by [].
  split;
    first exact ba.
  split;
    first exact bb.
  rewrite rep;
    move => ij;
    split;
    first by rewrite /= comp_lfun1r.
  rewrite /compressed /= !comp_lfun1l !comp_lfun1r.
  exact: cover.
- rewrite (bounded_expect_statement ba nd.1) (bounded_expect_statement bb ne.1) - !EFinD lee_fin.
  apply: ltW;
    move: cost.
  have er : a - eps/2 = reward Q h - eps.
    by rewrite /a - addrA - opprD - splitr.
  by rewrite er.
Qed.

Lemma admissible_transport_duality : finite_packing_certificate_statement ->
  forall (P : assertion (I * J)%type HK)
  (d : I -> 'End(H)) (e : J -> 'End(K)),
  admissible P -> normalized d -> normalized e ->
  transport P d e = ereal_sup (dual_values P d e).
Proof.
move => finite P d e ap nd ne.
apply/eqP;
  rewrite eq_le (transport_weak_duality d e ap) andbT.
have meq : raw_mass d = raw_mass e by rewrite nd.2 ne.2.
have [A [approx eqP]] := transport_admissible_approximation ap nd.1 ne.1 meq.
rewrite eqP;
  apply/ereal_supP => v [n -> ].
rewrite (bounded_transport_duality finite (approx.1 n).1 nd ne);
  apply: ereal_sup_le.
move => w [Y [Z [[byy [bzz ord]] eqw]]];
  exists Y, Z;
  split;
  last exact eqw.
split;
  first exact byy.
split;
  first exact bzz.
exact: le_trans_statement ord (approx.1 n).2.2.
Qed.

Lemma exact_transport_duality_statement  :
  (forall Q d e,
  admissible Q -> normalized d -> normalized e ->
  (@transport I J H K) Q d e = ereal_sup [set v | exists A B, (@transport_feasible I J H K) Q A B /\
    v = (expect (embed A) d + expect (embed B) e)%E])%R.
Proof. exact: admissible_transport_duality finite_packing_certificate. Qed.

End GenericDuality.

(* AdmissiblePartialDuality *)

Section GenericPartialDuality.
Context {I J : countType} {H K : chsType}.
Local Notation HK := (@default_tchsType H K).
Definition partial_dual_values (Q : assertion (I * J)%type HK)
  (d : I -> 'End(H)) (e : J -> 'End(K)) : set (\bar R) :=
  [set v | exists A B lambda,
  (bounded (embed A) /\
  bounded (embed B) /\
  (forall i, A i ⊑ 0) /\ (forall j, B j ⊑ 0) /\
  0 <= lambda /\
  le (shift lambda (embed (raw_split A B))) Q) /\
  v = (expect (embed A) d +
  expect (embed B) e +
  (lambda * (raw_mass d + raw_mass e - 1))%:E)%E].

Lemma partial_dual_below_transport (Q : assertion (I * J)%type HK)
  (d : I -> 'End(H)) (e : J -> 'End(K)) :
  admissible Q ->
  (ereal_sup (partial_dual_values Q d e) <= partial_transport Q 1 d e)%E.
Proof.
move => aq;
  apply/ereal_supP => v [A [B [lambda [[ba [bb [na [nb [l0 ord]]]]] -> ]]]].
apply/ereal_infP => w [g [pg -> ]].
exact: partial_weak_duality aq ba bb na nb l0 ord pg.
Qed.

Lemma admissible_partial_duality_generic
  (Q : assertion (I * J)%type HK)
  (d : I -> 'End(H)) (e : J -> 'End(K)) :
  admissible Q -> state_wf d -> state_wf e ->
  partial_transport Q 1 d e = ereal_sup (partial_dual_values Q d e).
Proof.
move => aq wd we.
apply/eqP;
  rewrite eq_le (partial_dual_below_transport d e aq) andbT.
rewrite (cemetery_transport aq wd we).
rewrite (admissible_transport_duality
  finite_packing_certificate
  (cemetery_cost_admissible aq) (cemetery_state_normalized wd)
  (cemetery_state_normalized we)).
apply: ereal_sup_le => v [Phi [Psi [[bp [bq cover]] -> ]]].
exists (normalized_left Phi Psi), (normalized_right Phi Psi),
  (normalized_multiplier Phi Psi);
  split.
- split;
    first exact: normalized_left_bounded bp.
  split;
    first exact: normalized_right_bounded bq.
  split;
    first exact: normalized_left_nonpositive bq cover.
  split;
    first exact: normalized_right_nonpositive bp cover.
  split;
    first exact: normalized_multiplier_nonnegative bp bq cover.
  exact: normalized_live_cover cover.
- symmetry;
    exact: normalized_dual_value bp bq wd we.
Qed.

Lemma partial_transport_duality_statement  :
  (forall Q d e,
  admissible Q -> state_wf d -> state_wf e ->
  (@partial_transport I J H K) Q 1 d e = ereal_sup [set v | exists A B lambda,
    (@partial_transport_feasible I J H K) Q A B lambda /\ v = (@partial_transport_dual_value I J H K) d e A B lambda])%R.
Proof. exact: admissible_partial_duality_generic. Qed.

End GenericPartialDuality.
