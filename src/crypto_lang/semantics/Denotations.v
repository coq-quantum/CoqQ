(**md
# CQ semantics and recursion over actual procedures

CQDenotation and CQProcedures sum channels at each configuration index.
CQComposition relates sequential programs to kernel composition. CQWhile
and CQRecursion give the concrete unfolding laws, with no bound on the
call graph. EventLaws proves countable additivity of disjoint returns.
CQKernels indexes native outputs by their support. CQHistory composes real
member calls with a prescribed return record. KernelSemantics derives
continuity and least fixed points for the command and procedure equations.
NativeLimits identifies the simultaneous join on the original value domains.
CQSafe and CQPresent give presentations for arbitrary native kernel rows.
NativeSemantics proves one-step commutation and leastness.
NativeContinuity proves continuity of commands, loops and procedure unfolding.
*)
From HB Require Import structures.
From mathcomp Require Import boot order algebra sesquilinear.
From mathcomp.finmap Require Import finmap.
From quantum.external Require Import complex.
From mathcomp.reals Require Import reals.
From mathcomp.classical Require Import boolp classical_sets functions cardinality.
From mathcomp.analysis Require Import topology normedtype sequences.
From quantum Require Import mcextra mcaextra notation mxpred extnum ctopology svd
  mxnorm hermitian inhabited prodvect tensor tensor2 lfpred superop quantum
  hspace summable qreg.
From quantum.example.relational Require Import language cqstate coupling.
From Stdlib Require Import List String Bool ClassicalDescription
  ClassicalEpsilon ProofIrrelevance FunctionalExtensionality.
From quantum.crypto_lang Require Import permission.
From quantum.crypto_lang.semantics Require Import Execution.
From quantum.crypto_lang.semantics Require Kernels.
Import (coercions) Kernels.

Import GRing.Theory Num.Theory Order.POrderTheory HermitianTopology ExtNumTopology.
Import VDistr.Exports language.VNDistr.Exports Summable.Exports.
Import ListNotations.

Unset Universe Polymorphism.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope lfun_scope.

Module CQState.
(* Visible configuration index. Only globals and locals are assignments.
   References, layout and fresh id are interpretation data. PrivateIndex
   separates these parts and extends the index by the private blocks.
   Only routes, never the carrier of native values, need a choiceType. *)
Record Metadata := Meta {
  meta_globals : GlobalsStore;
  meta_locals : Locals;
  meta_references : QEnv;
  meta_layout : Layout;
  meta_fresh : nat
}.

Definition reify_state (s : State) : Metadata :=
  Meta (globals s) (locals s) (references s) (projT1 (heap s)) (fresh_id s).

Definition build_state (m : Metadata) (rho : Density (meta_layout m)) : State :=
  MkState (meta_globals m) (meta_locals m) (meta_references m)
    (existT Density (meta_layout m) rho) (meta_fresh m).

Arguments build_state m rho : clear implicits.

Lemma reify_build m rho : reify_state (build_state m rho) = m.
Proof.
by case: m rho.
Qed.

Lemma build_reify s : build_state (reify_state s) (projT2 (heap s)) = s.
Proof.
by case: s=> g l e [L rho] n.
Qed.

Definition Space (m : Metadata) := 'Ht (layout_type (meta_layout m)).

Definition RawState := forall m : Metadata, 'End(Space m).

Definition Kernel := forall input output : Metadata, 'SO(Space input, Space output).

Definition Channel (input : Metadata) :=
  {
    output : Metadata & 'CP(Space input, Space output) }.

Definition state_at (output : Metadata) (s : State) : 'End(Space output) :=
  match excluded_middle_informative (reify_state s = output) with
  | left e => eq_rect (reify_state s) (fun m => 'End(Space m))
    (projT2 (heap s)) output e
  | right _ => 0
  end.

Lemma state_at_build m rho : state_at m (build_state m rho) = rho.
Proof.
case: m rho=> g l env L n rho; rewrite /state_at /build_state /reify_state /=.
case: excluded_middle_informative=> [e|h]; last by exfalso; apply: h.
by have -> : e = Logic.eq_refl _ := proof_irrelevance _ _ _.
Qed.

Lemma state_at_other m s : reify_state s <> m -> state_at m s = 0.
Proof.
by rewrite /state_at; case: excluded_middle_informative.
Qed.

Definition channel_at input output (branch : Channel input) :
    'SO(Space input, Space output) :=
  match branch with existT target op =>
    match excluded_middle_informative (target = output) with
    | left e => eq_rect target (fun m => 'SO(Space input, Space m)) op output e
    | right _ => 0
    end
  end.

Definition apply_channel input (rho : 'End(Space input)) (branch : Channel input) : State :=
  match branch with existT output op => build_state output (op rho) end.

Lemma channel_at_apply input output (branch : Channel input) rho :
  channel_at output branch rho = state_at output (apply_channel rho branch).
Proof.
case: branch=> target op; rewrite /channel_at /apply_channel.
case: excluded_middle_informative=> [e|h].
- subst output.
  by rewrite state_at_build.
- have H : reify_state (build_state target (op rho)) <> output by rewrite reify_build.
  rewrite (state_at_other H).
  by rewrite soE.
Qed.

Definition aggregate_state (I : choiceType) (run : I -> option State) : RawState :=
  fun output => sum (fun i => if run i is Some s then state_at output s else 0).

Definition aggregate_channel (I : choiceType) input (run : I -> option (Channel input))
    (output : Metadata) : 'SO(Space input, Space output) :=
  sum (fun i => if run i is Some op then channel_at output op else 0).

End CQState.

Module CQAggregation.
Import CQState.

(* Rectangular superoperators cover allocation and partial trace. *)
Lemma aggregate_apply (I : choiceType) input (run : I -> option (Channel input)) output rho :
  summable (fun i => if run i is Some op then channel_at output op else 0) ->
  aggregate_channel run output rho =
  aggregate_state (fun i => option_map (apply_channel rho) (run i)) output.
Proof.
move=> H; rewrite /aggregate_channel Kernels.sum_apply // /aggregate_state.
apply: cqstate.eq_sum=> i; case: (run i)=> [op|] /=.
- exact: channel_at_apply.
- by rewrite soE.
Qed.

Lemma state_at_positive output s : admissible s -> state_at output s \is psdlf.
Proof.
rewrite /state_at; case: excluded_middle_informative=> [e|_].
- subst output.
  by case: s=> g l env [L rho] n.
- move=> _.
  exact: is_psdlf.
Qed.

Lemma state_at_trace_bound output s : admissible s ->
  0 <= \Tr (state_at output s) <= mass s.
Proof.
move=> P; rewrite /state_at; case: excluded_middle_informative=> [e|_].
- subst output.
  case: s P=> g l env [L rho] n /= P.
  by rewrite /mass /weight /= psdlf_trlf // lexx.
- by rewrite linear0 /= (positive_weight P) lexx.
Qed.

Lemma state_family_summable (I : choiceType) (run : I -> option State) b output :
  safe_family b run ->
  summable (fun i => if run i is Some s then state_at output s else 0).
Proof.
move=> [P [_ bound]]; apply: psum_ubounded_summable; exists b=> A.
apply: (le_trans _ (bound A)); rewrite /psum /normf.
apply: ler_sum=> i _; case E: (run (val i))=> [s|] /=; last by rewrite normr0.
rewrite psd_trfnorm; first exact: state_at_positive (P _ _ E).
exact: (andP (state_at_trace_bound output (P _ _ E))).2.
Qed.

Lemma channel_at_cp input output (op : Channel input) : channel_at output op \is cpmap.
Proof.
case: op=> target E; rewrite /channel_at.
case: excluded_middle_informative=> [e|_]; first by subst output; exact: is_cpmap.
exact: is_cpmap.
Qed.

Lemma channel_family_summable (I : choiceType) input (run : I ->
  option (Channel input)) b output :
  safe_family b (fun i => option_map (apply_channel (\1 : 'End(Space input))) (run i)) ->
  summable (fun i => if run i is Some op then channel_at output op else 0).
Proof.
move=> [P [_ bound]]; apply: Kernels.cp_trace_summable.
- move=> i; case: (run i)=> [op|] /=; first exact: channel_at_cp.
  exact: is_cpmap.
- move=> A; apply: (le_trans _ (bound A)); rewrite /psum.
  apply: ler_sum=> i _; case E: (run (val i))=> [op|] /=; last by rewrite soE linear0.
  rewrite channel_at_apply.
  have Pos := P (val i) (apply_channel (\1 : 'End(Space input)) op).
  rewrite E /= in Pos.
  exact: (andP (state_at_trace_bound output (Pos erefl))).2.
Qed.

Lemma aggregate_channel_positive (I : choiceType) input
    (run : I -> option (Channel input)) output :
  summable (fun i => if run i is Some op then channel_at output op else 0) ->
  aggregate_channel run output \is cpmap.
Proof.
move=> H; rewrite -geso0_cpE /aggregate_channel.
apply: lim_gev_near; first exact: norm_bounded_cvg H.
near=> A; apply: sumv_ge0=> i _; case: (run (val i))=> [op|] /=.
- by rewrite geso0_cpE channel_at_cp.
- exact: lexx.
Unshelve.
end_near.
Qed.

Definition finite_mass (d : RawState) (xs : seq.seq Metadata) : hermitian.C :=
  List.fold_right (fun m rest => \Tr (d m) + rest) 0 xs.

Definition supported (d : RawState) : Prop :=
  exists enumerate : nat -> option Metadata,
    forall m, d m <> 0 -> exists n, enumerate n = Some m.

Record CQState := CQStateDef {
  density : RawState;
  density_positive : forall m, density m \is psdlf;
  density_mass : forall xs, List.NoDup xs -> finite_mass density xs <= 1;
  density_support : supported density
}.

Lemma state_at_trace output s :
  \Tr (state_at output s) =
  if excluded_middle_informative (reify_state s = output) then mass s else 0.
Proof.
rewrite /state_at; destruct (excluded_middle_informative (reify_state s = output)) as [e|e].
- subst output.
  by case: s=> g l env [L rho] n.
- by rewrite linear0.
Qed.

Lemma finite_mass_zero xs : finite_mass (fun _ => 0) xs = 0.
Proof.
elim: xs=> [|m xs IH]; first by [].
change (\Tr (0 : 'End(Space m)) + finite_mass (fun _ => 0) xs = 0).
by rewrite linear0 IH add0r.
Qed.

Lemma finite_mass_ext xs (d e : RawState) :
  (forall m, List.In m xs -> d m = e m) -> finite_mass d xs = finite_mass e xs.
Proof.
elim: xs=> [|m xs IH] H //=.
rewrite /finite_mass /= (H m (or_introl erefl)).
congr (_ + _).
apply: IH=> n hn.
exact: H n (or_intror hn).
Qed.

Lemma finite_mass_absent xs s :
  ~ List.In (reify_state s) xs -> finite_mass (fun m => state_at m s) xs = 0.
Proof.
move=> H; rewrite -(finite_mass_zero xs); apply: finite_mass_ext=> m hm.
apply: state_at_other=> e.
apply: H.
by rewrite e.
Qed.

Lemma finite_mass_single xs s : List.NoDup xs ->
  finite_mass (fun m => state_at m s) xs =
  if excluded_middle_informative (List.In (reify_state s) xs) then mass s else 0.
Proof.
move=> ND; induction ND as [|m xs absent nd IH].
- simpl.
  by case: excluded_middle_informative.
- change (\Tr (state_at m s) + finite_mass (fun n => state_at n s) xs =
    if excluded_middle_informative (List.In (reify_state s) (m :: xs)) then mass s else 0).
  rewrite state_at_trace.
  case: excluded_middle_informative=> [equal|different].
  + have H : ~ List.In (reify_state s) xs by rewrite equal.
    rewrite (finite_mass_absent H) addr0.
    case: excluded_middle_informative=> // notin.
    exfalso.
    apply: notin.
    by left; symmetry.
  + rewrite add0r IH.
    case: excluded_middle_informative=> [inside|outside];
    case: excluded_middle_informative=> [allinside|alloutside] //.
    * exfalso.
      apply: alloutside.
      exact: or_intror inside.
    * exfalso.
      case: allinside=> [e|e]; [apply: different; symmetry | apply: outside]; exact e.
Qed.

Lemma finite_mass_single_bound xs s : List.NoDup xs -> admissible s ->
  0 <= finite_mass (fun m => state_at m s) xs <= mass s.
Proof.
move=> nd P; rewrite (@finite_mass_single xs s nd).
destruct (excluded_middle_informative (List.In (reify_state s) xs)) as [inside|outside].
- apply/andP; split; [exact: positive_weight P | exact: lexx].
- apply/andP; split; [exact: lexx | exact: positive_weight P].
Qed.

Lemma scalar_dominated_summable (I : choiceType) (run : I -> option State) b
  (f : I -> hermitian.C) :
  safe_family b run -> (forall i, 0 <= f i <= result_mass (run i)) -> summable f.
Proof.
move=> [_ [_ bound]] H; apply: psum_ubounded_summable; exists b=> A.
apply: (le_trans _ (bound A)); rewrite /psum /normf.
apply: ler_sum=> i _; have [lo hi] := andP (H (val i)).
by rewrite ger0_norm.
Qed.

Lemma sum_add (I : choiceType) (f g : I -> hermitian.C) :
  summable f -> summable g -> sum (fun i => f i + g i) = sum f + sum g.
Proof.
move=> F G; change (sum (Summable.build F + Summable.build G) = sum f + sum g).
exact: summable_sumD.
Qed.

Lemma aggregate_trace (I : choiceType) (run : I -> option State) b output :
  safe_family b run ->
  \Tr (aggregate_state run output) =
  sum (fun i => if run i is Some s then \Tr (state_at output s) else 0).
Proof.
move=> safe; rewrite /aggregate_state.
have H := state_family_summable output safe.
have L : linear (fun rho : 'End(Space output) => \Tr rho).
  by move=> a x y; rewrite linearP.
rewrite (cqstate.cvg_linearP_sum L (norm_bounded_cvg H)).
apply: cqstate.eq_sum=> i; rewrite /comp /=.
by case: (run i)=> [s|] /=; rewrite ?linear0.
Qed.

Lemma aggregate_finite_mass (I : choiceType) (run : I -> option State) b xs :
  safe_family b run -> List.NoDup xs ->
  finite_mass (aggregate_state run) xs =
  sum (fun i => if run i is Some s then finite_mass (fun m => state_at m s) xs else 0).
Proof.
move=> safe ND; induction ND as [|m xs absent nd IH].
- transitivity (sum (fun _ : I => (0 : hermitian.C))).
  + symmetry.
    exact: summable_sum_cst0.
  + by apply: cqstate.eq_sum=> i; case: (run i).
- change (\Tr (aggregate_state run m) + finite_mass (aggregate_state run) xs =
    sum (fun i => if run i is Some s then finite_mass (fun n =>
      state_at n s) (m :: xs) else 0)).
  rewrite (aggregate_trace m safe) IH.
  have F : summable (fun i => if run i is Some s then \Tr (state_at m s) else 0).
    apply (@scalar_dominated_summable I run b _ safe)=> i.
    case E: (run i)=> [s|] /=; last by rewrite lexx.
    exact (@state_at_trace_bound m s (proj1 safe _ _ E)).
  have G : summable (fun i => if run i is Some s then finite_mass (fun n =>
    state_at n s) xs else 0).
    apply (@scalar_dominated_summable I run b _ safe)=> i.
    case E: (run i)=> [s|] /=; last by rewrite lexx.
    exact (@finite_mass_single_bound xs s nd (proj1 safe _ _ E)).
  rewrite -(sum_add F G); apply: cqstate.eq_sum=> i.
  case: (run i)=> [s|] //=.
  by rewrite add0r.
Qed.

Lemma aggregate_mass_bound (I : choiceType) (run : I -> option State) b xs :
  safe_family b run -> List.NoDup xs -> finite_mass (aggregate_state run) xs <= b.
Proof.
move=> safe nd; rewrite (@aggregate_finite_mass I run b xs safe nd).
pose f i := if run i is Some s then finite_mass (fun m => state_at m s) xs else 0.
have H i : 0 <= f i <= result_mass (run i).
  rewrite /f; case E: (run i)=> [s|] /=; last by rewrite lexx.
  exact (@finite_mass_single_bound xs s nd (proj1 safe _ _ E)).
have S := @scalar_dominated_summable I run b f safe H.
apply: etlim_le; first exact: norm_bounded_cvg S.
move=> A; apply: (le_trans _ (proj2 (proj2 safe) A)); rewrite /psum.
apply: ler_sum=> i _.
exact: (andP (H (val i))).2.
Qed.

Lemma aggregate_positive (I : choiceType) (run : I -> option State) b output :
  safe_family b run -> aggregate_state run output \is psdlf.
Proof.
move=> safe; rewrite psdlfE /aggregate_state.
apply: lim_gev_near; first exact: norm_bounded_cvg (state_family_summable output safe).
near=> A; apply: sumv_ge0=> i _; case E: (run (val i))=> [s|] /=.
- rewrite -psdlfE.
  exact: state_at_positive (proj1 safe _ _ E).
- exact: lexx.
Unshelve.
end_near.
Qed.

Definition enumerate_results (I : countType) (run : I -> option State) n : option Metadata :=
  match @choice.unpickle I n with
  | Some i => option_map reify_state (run i)
  | None => None
  end.

Lemma aggregate_supported (I : countType) (run : I -> option State) : supported
  (aggregate_state run).
Proof.
exists (enumerate_results run)=> output nonzero.
apply Classical_Prop.NNPP=> noindex; apply: nonzero.
rewrite /aggregate_state -(summable_sum_cst0 (I := I) (V := 'End(Space output))).
apply: cqstate.eq_sum=> i; case E: (run i)=> [s|] //=.
apply: state_at_other=> e; apply: noindex; exists (choice.pickle i).
by rewrite /enumerate_results choice.pickleK E /= e.
exact: summable_sum_cst0.
Qed.

Definition of_branches (I : countType) (run : I -> option State) b
    (safe : safe_family b run) (bound : b <= 1) : CQState :=
  {| density := aggregate_state run;
    density_positive := fun m => aggregate_positive m safe;
    density_mass := fun xs nd => le_trans (aggregate_mass_bound safe nd) bound;
    density_support := aggregate_supported run |}.

End CQAggregation.

Module CQExecution.
Import CQState.

Definition Branch (m : Metadata) := option (Channel m).

Definition apply_branch m (rho : Density (meta_layout m)) (b : Branch m) :=
  option_map (CQState.apply_channel rho) b.

Definition output_metadata (L : Layout) (s : State) :=
  Meta (globals s) (locals s) (references s) L (fresh_id s).

Definition classical (f : State -> option State) (m : Metadata) : Branch m :=
  match f (build_state m 0) with
  | Some t => Some (existT _ (output_metadata (meta_layout m) t) (CPMap.clone _ _ (\:1) _))
  | None => None
  end.

Definition follow m (b : Branch m) (next : forall n, Branch n) : Branch m :=
  match b with
  | Some (existT n E) => match next n with
    | Some (existT k F) => Some (existT _ k (CPMap.clone _ _ (F :o E) _))
    | None => None end
  | None => None end.

Lemma followE (m : Metadata) (rho : Density (meta_layout m))
    (b : Branch m) (next : forall n, Branch n) :
  apply_branch rho (follow b next) =
  bind b (fun b => match b with existT n E => apply_branch (E rho) (next n) end).
Proof.
by case: b=> [[n E]|] //=; case: (next n)=> [[k F]|] //=; rewrite comp_soE.
Qed.

Lemma apply_some m n (E : 'CP(Space m, Space n)) rho :
  apply_branch rho (Some (existT _ n E)) = Some (build_state n (E rho)).
Proof.
reflexivity.
Qed.

Lemma apply_none m (rho : Density (meta_layout m)) :
  apply_branch rho None = None.
Proof.
reflexivity.
Qed.

Local Opaque follow apply_branch.

Lemma follow_simulation m rho (b : Branch m) next (f : State -> option State) :
  (forall n sigma, apply_branch sigma (next n) = f (build_state n sigma)) ->
  apply_branch rho (follow b next) = bind (apply_branch rho b) f.
Proof.
intros H; rewrite followE.
destruct b as [[n E]|].
- rewrite apply_some; cbn [bind].
  exact (H n (E rho)).
- rewrite apply_none; reflexivity.
Qed.

Local Transparent follow apply_branch.

Lemma value_heap o s e h : value_of o (with_heap s h) e = value_of o s e.
Proof.
elim: e=> [x|A x|A B f e IH|a IHa b IHb] //=; by rewrite ?IH ?IHa ?IHb.
Qed.

Lemma typed_heap T o s e h : typed_value T o (with_heap s h) e = typed_value T o s e.
Proof.
by rewrite /typed_value value_heap.
Qed.

Lemma values_heap o s es h : values_of o (with_heap s h) es = values_of o s es.
Proof.
elim: es=> [|e es IH] //=; by rewrite value_heap IH.
Qed.

Lemma store_heap o s x v h : store_value o (with_heap s h) x v =
  option_map (fun t => with_heap t h) (store_value o s x v).
Proof.
rewrite /store_value /with_heap /=; case: slot=> [[a|]|] //=; by case: o.
Qed.

Lemma write_heap o dst v s h : write_value o dst v (with_heap s h) =
  option_map (fun t => with_heap t h) (write_value o dst v s).
Proof.
elim: dst s v=> [|x|A B a IHa b IHb] s v //=.
- exact: store_heap.
- case: as_type=> [p|] //=; rewrite IHa; case: write_value=> [t|] //=; exact: IHb.
Qed.

Lemma declare_heap d e o s h : declare_value d e o (with_heap s h) =
  option_map (fun t => with_heap t h) (declare_value d e o s).
Proof.
rewrite /declare_value /with_heap /=; case: slot=> [x|] //=.
case: e=> [e|] //=; rewrite -/(with_heap s h) typed_heap.
by case: typed_value.
Qed.

Lemma classicalE f m rho :
  f (build_state m rho) = option_map (fun t => with_heap t (existT Density (meta_layout m) rho))
    (f (build_state m 0)) ->
  apply_branch rho (classical f m) = f (build_state m rho).
Proof.
move=> ->; rewrite /classical; case: (f (build_state m 0))=> [t|] //=.
by rewrite /CQState.apply_channel /build_state /output_metadata id_soE.
Qed.

Lemma classical_writeE o dst v m rho :
  apply_branch rho (classical (write_value o dst v) m) =
    write_value o dst v (build_state m rho).
Proof.
apply: classicalE.
exact: (@write_heap o dst v (build_state m 0) (existT Density (meta_layout m) rho)).
Qed.

Lemma classical_declareE d e o m rho :
  apply_branch rho (classical (declare_value d e o) m) =
    declare_value d e o (build_state m rho).
Proof.
apply: classicalE.
exact: (@declare_heap d e o (build_state m 0) (existT Density (meta_layout m) rho)).
Qed.

Definition heap_step (m : Metadata)
  (ch : QuantumChannels.HeapChannel (meta_layout m))
  (finish : QStore -> State) : Branch m :=
  match ch with
  | Some (existT L E) => Some (existT _ (output_metadata L (finish (existT Density L 0))) E)
  | None => None end.

Arguments heap_step m ch finish : clear implicits.

Lemma heap_stepE m rho ch finish :
  (forall L x, finish (existT Density L x) =
    with_heap (finish (existT Density L 0)) (existT Density L x)) ->
  apply_branch rho (heap_step m ch finish) =
  option_map finish (QuantumChannels.apply_channel rho ch).
Proof.
move=> H; case: ch=> [[L E]|] //=.
rewrite (H L (E rho)) /CQState.apply_channel /build_state /output_metadata; reflexivity.
Qed.

Definition close (before after : Metadata) (restore : State -> State) : Branch after :=
  heap_step after (QuantumChannels.close_channel (meta_layout before) (meta_layout after))
    (fun h => restore (with_heap (build_state after 0) h)).

Definition fresh d m : Branch m :=
  match meta_references m (qdecl_name d) with
  | Some _ => None
  | None =>
    let r := LocalRoot (meta_fresh m) in
    heap_step m (QuantumChannels.alloc_channel r (qdecl_type d) (meta_layout m))
      (fun h => MkState (meta_globals m) (meta_locals m)
        (put_qenv (meta_references m) (qdecl_name d) (VRegion (r, []))) h (S (meta_fresh m)))
  end.

Lemma freshE d m rho : apply_branch rho (fresh d m) = fresh_quantum d (build_state m rho).
Proof.
rewrite /fresh /fresh_quantum /build_state /=;
  case: (meta_references m (qdecl_name d))=> [v|] //=.
rewrite (@heap_stepE m rho _ _ (fun L x => Logic.eq_refl _)).
rewrite QuantumChannels.alloc_channelE /alloc; by case: has.
Qed.

Definition gate o e r m : Branch m :=
  let s := build_state m 0 in
  take v <- single_view s r in take t <- view_type v (heap s) in
  take U <- typed_value (Gate t) o s e in
  heap_step m (QuantumChannels.gate_channel v U (meta_layout m)) (with_heap s).

Definition initialize o r e m : Branch m :=
  let s := build_state m 0 in
  take v <- single_view s r in take t <- view_type v (heap s) in
  take phi <- typed_value (Ket t) o s e in
  heap_step m (QuantumChannels.init_channel v phi (meta_layout m)) (with_heap s).

Lemma typed_build T o m e rho : typed_value T o (build_state m rho) e =
  typed_value T o (build_state m 0) e.
Proof.
exact: (@typed_heap T o (build_state m 0) e (existT Density (meta_layout m) rho)).
Qed.

Lemma value_build o m e rho : value_of o (build_state m rho) e = value_of o (build_state m 0) e.
Proof.
exact: (@value_heap o (build_state m 0) e (existT Density (meta_layout m) rho)).
Qed.

Lemma values_build o m es rho : values_of o (build_state m rho) es =
  values_of o (build_state m 0) es.
Proof.
exact: (@values_heap o (build_state m 0) es (existT Density (meta_layout m) rho)).
Qed.

Lemma single_build m r rho : single_view (build_state m rho) r =
  single_view (build_state m 0) r.
Proof.
reflexivity.
Qed.

Lemma view_build m v rho : view_type v (heap (build_state m rho)) =
  view_type v (heap (build_state m 0)).
Proof.
reflexivity.
Qed.

Lemma mapped_heap m rho (ch : option QStore) :
  option_map (with_heap (build_state m 0)) ch =
  bind ch (fun h => Some (with_heap (build_state m rho) h)).
Proof.
by case: ch.
Qed.

Lemma gateE o e r m rho : apply_branch rho (gate o e r m) =
  apply_view o r e (build_state m rho).
Proof.
rewrite /gate /apply_view (@single_build m r rho).
case: single_view=> [v|] //=; rewrite (@view_build m v rho); case: view_type=> [t|] //=.
rewrite (@typed_build (Gate t) o m e rho); case: typed_value=> [U|] //=.
rewrite (@heap_stepE m rho _ _ (fun L x => Logic.eq_refl _)).
rewrite QuantumChannels.gate_channelE.
exact: (@mapped_heap m rho (@on_gate t v U (heap (build_state m rho)))).
Qed.

Lemma initializeE o r e m rho : apply_branch rho (initialize o r e m) =
  init_view o r e (build_state m rho).
Proof.
rewrite /initialize /init_view (@single_build m r rho).
case: single_view=> [v|] //=; rewrite (@view_build m v rho); case: view_type=> [t|] //=.
rewrite (@typed_build (Ket t) o m e rho); case: typed_value=> [U|] //=.
rewrite (@heap_stepE m rho _ _ (fun L x => Logic.eq_refl _)).
rewrite QuantumChannels.init_channelE.
exact: (@mapped_heap m rho (@on_init t v U (heap (build_state m rho)))).
Qed.

Definition exit (before after : Metadata) : Branch after :=
  heap_step after (QuantumChannels.close_channel (meta_layout before) (meta_layout after))
    (fun h => MkState (meta_globals after)
      (List.filter (fun kv => match slot (fst kv) (meta_locals before) with
        | Some _ => true | None => false end) (meta_locals after))
      (meta_references before) h (meta_fresh after)).

Definition restore (before after : Metadata) : Branch after :=
  heap_step after (QuantumChannels.close_channel (meta_layout before) (meta_layout after))
    (fun h => MkState (meta_globals after) (meta_locals before)
      (meta_references before) h (meta_fresh after)).

Lemma exitE before after rho sigma :
  apply_branch rho (exit before after) = scope_exit (build_state before sigma)
    (build_state after rho).
Proof.
rewrite /exit (@heap_stepE after rho _ _ (fun L x => Logic.eq_refl _)).
rewrite QuantumChannels.close_channelE /scope_exit /release_to /build_state /=.
by case: close_prefix.
Qed.

Lemma restoreE before after rho sigma :
  apply_branch rho (restore before after) = return_to (build_state before sigma)
    (build_state after rho).
Proof.
rewrite /restore (@heap_stepE after rho _ _ (fun L x => Logic.eq_refl _)).
rewrite QuantumChannels.close_channelE /return_to /release_to /build_state /=.
by case: close_prefix.
Qed.

Definition entry p args views := classical (enter_proc p args views).

Lemma entryE p args views m rho :
  apply_branch rho (entry p args views m) = enter_proc p args views (build_state m rho).
Proof.
apply: classicalE; rewrite /enter_proc /build_state /= /view_type /=.
case: andb=> //=; case: bind_classical=> [l|] //=; by case: bind_qargs.
Qed.

Definition scale_positive H (a : hermitian.C) (Pa : 0 <= a) : 'CP(H).
Proof.
apply: (CPMap_Build (f := a *: (\:1 : 'SO(H)))).
rewrite -geso0_cpE; apply: scalev_ge0 Pa _; exact: cp_geso0.
Defined.

Definition scale (a : hermitian.C) (Pa : 0 <= a) (m : Metadata) : Branch m :=
  Some (existT _ m (scale_positive (Space m) Pa)).
Arguments scale a Pa m : clear implicits.

Lemma scaleE a Pa m rho : apply_branch rho (scale a Pa m) =
  Some (with_heap (build_state m rho) (scale_store a (heap (build_state m rho)))).
Proof.
by rewrite /scale /apply_branch /CQState.apply_channel /scale_positive
  /scale_store /with_heap /build_state /= !soE.
Qed.

Definition sample (T : Type) o dst e i m : Branch m :=
  take d <- typed_value (Distribution T) o (build_state m 0) e in
  take x <- sample_outcome d i in
  follow (scale (sample_weight d i) (sample_weight_nonnegative d i) m)
    (classical (write_value o dst (Box x))).

Lemma sampleE (T : Type) o dst e i m rho :
  apply_branch rho (sample T o dst e i m) = sample_index T o dst e i (build_state m rho).
Proof.
rewrite /sample /sample_index (@typed_build (Distribution T) o m e rho).
destruct (typed_value (Distribution T) o (build_state m 0) e) as [d|];
  cbn [bind]; last reflexivity.
destruct (sample_outcome d i) as [x|]; cbn [bind]; last reflexivity.
rewrite (@follow_simulation m rho _ _ (write_value o dst (Box x))
  (fun n sigma => @classical_writeE o dst (Box x) n sigma)).
by rewrite scaleE.
Qed.

Definition measure o out dst e r i m : Branch m :=
  let s := build_state m 0 in
  take v <- single_view s r in take t <- view_type v (heap s) in
  take M <- typed_value (Instrument out t) o s e in
  take x <- List.nth_error (enum (eval_qtype out)) i in
  follow (heap_step m (QuantumChannels.measure_channel v M x (meta_layout m)) (with_heap s))
    (classical (write_value o dst (Box x))).

Lemma measureE o out dst e r i m rho :
  apply_branch rho (measure o out dst e r i m) =
    measure_index o out dst e r i (build_state m rho).
Proof.
rewrite /measure /measure_index (@single_build m r rho).
case: single_view=> [v|] //=; rewrite (@view_build m v rho); case: view_type=> [t|] //=.
rewrite (@typed_build (Instrument out t) o m e rho); case: typed_value=> [M|] //=.
case: List.nth_error=> [x|] //=.
rewrite (@follow_simulation m rho _ _ (write_value o dst (Box x))
  (fun n sigma => @classical_writeE o dst (Box x) n sigma)).
rewrite (@heap_stepE m rho _ _ (fun L x => Logic.eq_refl _)).
rewrite QuantumChannels.measure_channelE.
change (bind (option_map (with_heap (build_state m 0))
  (@on_measure t out v M x (heap (build_state m rho)))) (write_value o dst (Box x)) =
  bind (@on_measure t out v M x (heap (build_state m rho)))
    (fun h => write_value o dst (Box x) (with_heap (build_state m rho) h))).
by case: (@on_measure t out v M x (heap (build_state m rho))).
Qed.

Definition assignment o dst e m : Branch m :=
  take v <- value_of o (build_state m 0) e in classical (write_value o dst v) m.

Lemma assignmentE o dst e m rho : apply_branch rho (assignment o dst e m) =
  bind (value_of o (build_state m rho) e) (fun v => write_value o dst v (build_state m rho)).
Proof.
rewrite /assignment (@value_build o m e rho).
by case: value_of=> [v|] //=; rewrite classical_writeE.
Qed.

Definition skip m : Branch m := Some (existT _ m (CPMap.clone _ _ (\:1) _)).

Lemma skipE m rho : apply_branch rho (skip m) = Some (build_state m rho).
Proof.
by rewrite /skip /apply_branch /CQState.apply_channel /= id_soE.
Qed.

Definition call_finish o dst p (before done : Metadata) : Branch done :=
  take x <- typed_value (proc_result p) (owner_name p) (build_state done 0) (proc_return p) in
  follow (restore before done) (classical (write_value o dst (Box x))).

Lemma call_finishE o dst p before done rho sigma :
  apply_branch rho (call_finish o dst p before done) =
  bind (typed_value (proc_result p) (owner_name p) (build_state done rho) (proc_return p))
    (fun x => bind (return_to (build_state before sigma) (build_state done rho))
      (write_value o dst (Box x))).
Proof.
rewrite /call_finish (@typed_build _ _ _ _ rho).
case: typed_value=> [x|] //=.
rewrite (@follow_simulation done rho _ _ (write_value o dst (Box x))
  (fun n eta => @classical_writeE o dst (Box x) n eta)).
by rewrite (@restoreE before done rho sigma).
Qed.

Fixpoint route_channel (r : Route) o (c : Cmd) (m : Metadata) {struct r} : Branch m :=
  match r, c with
  | Atomic, CSkip => skip m
  | Atomic, CDeclare d e => classical (declare_value d e o) m
  | Atomic, CAssign dst e => assignment o dst e m
  | OutcomeIndex i, CSample T dst e => sample T o dst e i m
  | Atomic, CQuantumDeclare d => fresh d m
  | Atomic, CQuantumInit r e => initialize o r e m
  | Atomic, CQuantumApply e r => gate o e r m
  | OutcomeIndex i, CMeasure out dst e r => measure o out dst e r i m
  | ThenDo a b, CSeq c1 c2 => follow (route_channel a o c1 m) (route_channel b o c2)
  | Nested a, CBlock body => follow (route_channel a o body m) (exit m)
  | Nested a, CIf e yes no => take test <- typed_value bool o (build_state m 0) e in
    follow (route_channel a o (if test then yes else no) m) (exit m)
  | Atomic, CWhile e body => take test <- typed_value bool o (build_state m 0) e in
    if test then None else skip m
  | ThenDo a b, CWhile e body => take test <- typed_value bool o (build_state m 0) e in
    if test then follow (follow (route_channel a o body m) (exit m))
      (route_channel b o c) else None
  | Nested a, CCall dst p es rs =>
    take args <- values_of o (build_state m 0) es in
    take views <- checked_registers (meta_references m) rs in
    follow (entry p args views m)
      (fun begin => follow (route_channel a (owner_name p) (proc_body p) begin)
        (call_finish o dst p m))
  | _, _ => None end.

Theorem route_channelE r o c m rho :
  apply_branch rho (route_channel r o c m) =
  eval_route r o c (build_state m rho).
Proof.
revert o c m rho.
induction r as [|i|r IH|a IHa b IHb]; intros o c m rho;
  destruct c as [| |c1 c2|body|d e|dst e|T dst e|e yes no|e body|
    dst p es rs|d|q e|e q|out dst e q];
  cbn [route_channel eval_route]; try reflexivity.
- exact: skipE.
- exact: classical_declareE.
- exact: assignmentE.
- rewrite (@typed_build bool o m e rho).
  case: typed_value=> [[|]|] //=; exact: skipE.
- exact: freshE.
- exact: initializeE.
- exact: gateE.
- exact: sampleE.
- exact: measureE.
- rewrite (@follow_simulation m rho _ _ (scope_exit (build_state m rho))
    (fun n sigma => @exitE m n sigma rho)).
  by rewrite IH.
- rewrite (@typed_build bool o m e rho).
  case: typed_value=> [test|] //=.
  rewrite (@follow_simulation m rho _ _ (scope_exit (build_state m rho))
    (fun n sigma => @exitE m n sigma rho)).
  by rewrite IH.
- rewrite (@values_build o m es rho).
  case: values_of=> [args|] //=; case: checked_registers=> [views|] //=.
  have K n sigma : apply_branch sigma
    (follow (route_channel r (owner_name p) (proc_body p) n) (call_finish o dst p m)) =
    bind (eval_route r (owner_name p) (proc_body p) (build_state n sigma))
      (fun done => bind (typed_value (proc_result p) (owner_name p) done (proc_return p))
        (fun x => bind (return_to (build_state m rho) done) (write_value o dst (Box x)))).
    rewrite (@follow_simulation n sigma _ _
      (fun done => bind (typed_value (proc_result p) (owner_name p) done (proc_return p))
        (fun x => bind (return_to (build_state m rho) done) (write_value o dst (Box x))))
      (fun done eta => @call_finishE o dst p m done eta rho)).
    by rewrite IH.
  rewrite (@follow_simulation m rho _ _
    (fun start => bind (eval_route r (owner_name p) (proc_body p) start)
      (fun done => bind (typed_value (proc_result p) (owner_name p) done (proc_return p))
        (fun x => bind (return_to (build_state m rho) done) (write_value o dst (Box x))))) K).
  by rewrite entryE.
- rewrite (@follow_simulation m rho _ _
    (eval_route b o c2) (fun n sigma => IHb o c2 n sigma)).
  by rewrite IHa.
- rewrite (@typed_build bool o m e rho).
  case: typed_value=> [[|]|] //=.
  rewrite (@follow_simulation m rho _ _ (eval_route b o (CWhile e body))
    (fun n sigma => IHb o (CWhile e body) n sigma)).
  rewrite (@follow_simulation m rho _ _ (scope_exit (build_state m rho))
    (fun n sigma => @exitE m n sigma rho)) IHa.
  by case: eval_route.
Qed.

End CQExecution.

Module CQDenotation.
Import CQState CQExecution CQAggregation.

(* Countable instruments present kernels over the unrestricted classical
   carrier. The denotation below is the summed kernel, not the instrument. *)
Definition Instrument := forall input : Metadata, Route -> Branch input.

Definition empty : Instrument := fun _ _ => None.

Definition Safe (A : Instrument) :=
  forall input (rho : 'End(Space input)), rho \is psdlf ->
    safe_family (\Tr rho) (fun r => apply_branch rho (A input r)).

Definition deterministic (step : forall m, Branch m) : Instrument :=
  fun m r => match r with Atomic => step m | _ => None end.

Definition outcomes (step : nat -> forall m, Branch m) : Instrument :=
  fun m r => match r with OutcomeIndex i => step i m | _ => None end.

Definition sequence (a b : Instrument) : Instrument := fun m r =>
  match r with ThenDo x y => follow (a m x) (fun n => b n y) | _ => None end.

Definition scope (a : Instrument) : Instrument := fun m r =>
  match r with Nested x => follow (a m x) (exit m) | _ => None end.

Definition conditional o e (a b : Instrument) : Instrument := fun m r =>
  match r with Nested x =>
    take test <- typed_value bool o (build_state m 0) e in
    follow ((if test then a else b) m x) (exit m)
  | _ => None end.

Definition loop_step o e (body next : Instrument) : Instrument := fun m r =>
  match r with
  | Atomic => take test <- typed_value bool o (build_state m 0) e in
    if test then None else skip m
  | ThenDo a b => take test <- typed_value bool o (build_state m 0) e in
    if test then follow (follow (body m a) (exit m)) (fun n => next n b) else None
  | _ => None end.

Fixpoint loop_iter n o e body : Instrument :=
  match n with O => empty | S k => loop_step o e body (loop_iter k o e body) end.

Fixpoint loop o e (body : Instrument) (r : Route) (m : Metadata) {struct r} : Branch m :=
  match r with
  | Atomic => take test <- typed_value bool o (build_state m 0) e in
    if test then None else skip m
  | ThenDo a b => take test <- typed_value bool o (build_state m 0) e in
    if test then follow (follow (body m a) (exit m)) (loop o e body b) else None
  | _ => None end.

Definition call o dst p es rs (body : Instrument) : Instrument := fun m r =>
  match r with Nested a =>
    take args <- values_of o (build_state m 0) es in
    take views <- checked_registers (meta_references m) rs in
    follow (entry p args views m)
      (fun begin => follow (body begin a) (call_finish o dst p m))
  | _ => None end.

Fixpoint instrument_at (r : Route) o (c : Cmd) (m : Metadata) {struct r} : Branch m :=
  match c with
  | CSkip => deterministic skip m r
  | CAbort => empty m r
  | CSeq a b => match r with
    | ThenDo x y => follow (instrument_at x o a m) (fun n => instrument_at y o b n)
    | _ => None end
  | CBlock a => match r with
    | Nested x => follow (instrument_at x o a m) (exit m)
    | _ => None end
  | CDeclare d e => deterministic (classical (declare_value d e o)) m r
  | CAssign dst e => deterministic (assignment o dst e) m r
  | CSample T dst e => outcomes (sample T o dst e) m r
  | CIf e a b => match r with
    | Nested x => take test <- typed_value bool o (build_state m 0) e in
      follow (instrument_at x o (if test then a else b) m) (exit m)
    | _ => None end
  | CWhile e a => match r with
    | Atomic => take test <- typed_value bool o (build_state m 0) e in
      if test then None else skip m
    | ThenDo x y => take test <- typed_value bool o (build_state m 0) e in
      if test then follow (follow (instrument_at x o a m) (exit m))
        (fun n => instrument_at y o c n) else None
    | _ => None end
  | CCall dst p es rs => match r with
    | Nested x => take args <- values_of o (build_state m 0) es in
      take views <- checked_registers (meta_references m) rs in
      follow (entry p args views m)
        (fun begin => follow (instrument_at x (owner_name p) (proc_body p) begin)
          (call_finish o dst p m))
    | _ => None end
  | CQuantumDeclare d => deterministic (fresh d) m r
  | CQuantumInit q e => deterministic (initialize o q e) m r
  | CQuantumApply e q => deterministic (gate o e q) m r
  | CMeasure out dst e q => outcomes (measure o out dst e q) m r
  end.

Definition instrument o c : Instrument := fun m r => instrument_at r o c m.

Definition proc_body_instrument p : Instrument := instrument (owner_name p) (proc_body p).

Lemma instrument_sequence o a b : instrument o (CSeq a b) =
  sequence (instrument o a) (instrument o b).
Proof.
apply functional_extensionality_dep; intro m.
apply functional_extensionality; intro r; destruct r; reflexivity.
Qed.

Lemma instrument_while o e body m r :
  instrument o (CWhile e body) m r = loop o e (instrument o body) r m.
Proof.
unfold instrument; revert m; induction r; intro m; cbn [instrument_at loop]; try reflexivity.
destruct (typed_value bool o (build_state m 0) e) as [[|]|]; cbn [bind]; try reflexivity.
f_equal; apply functional_extensionality_dep; intro n; exact (IHr2 n).
Qed.

Definition denote o c : CQState.Kernel :=
  fun input output => aggregate_channel (instrument o c input) output.

Definition operational o c input rho : RawState :=
  aggregate_state (fun r => eval_route r o c (build_state input rho)).
Arguments operational o c input rho : clear implicits.

Theorem instrument_execution r o c m :
  instrument o c m r = route_channel r o c m.
Proof.
unfold instrument; revert o c m; induction r as [|i|r IH|a IHa b IHb];
  intros o c m; destruct c as [| |c1 c2|c|d e|dst e|T dst e|e c1 c2|e c|dst p es
    rs|d|r' e|e r'|out dst e r'];
  cbn [instrument instrument_at deterministic empty outcomes route_channel]; try reflexivity.
- rewrite IH; reflexivity.
- destruct (typed_value bool o (build_state m 0) e) as [[|]|]; cbn [bind];
    try rewrite IH; reflexivity.
- destruct (values_of o (build_state m 0) es) as [args|]; cbn [bind]; try reflexivity.
  destruct (checked_registers (meta_references m) rs) as [views|]; cbn [bind]; try reflexivity.
  f_equal; apply functional_extensionality_dep; intro begin.
  rewrite IH; reflexivity.
- rewrite IHa.
  f_equal; apply functional_extensionality_dep; intro n.
  apply IHb.
- destruct (typed_value bool o (build_state m 0) e) as [[|]|]; cbn [bind]; try reflexivity.
  rewrite IHa.
  f_equal; apply functional_extensionality_dep; intro n.
  exact (IHb o (CWhile e c) n).
Qed.

Theorem instrument_action r o c m rho :
  apply_branch rho (instrument o c m r) =
  eval_route r o c (build_state m rho).
Proof.
rewrite instrument_execution; exact: route_channelE.
Qed.

Lemma instrument_safe o c m rho : rho \is psdlf ->
  safe_family (\Tr rho) (fun r => apply_branch rho (instrument o c m r)).
Proof.
move=> P; have -> : (fun r => apply_branch rho (instrument o c m r)) =
  (fun r => eval_route r o c (build_state m rho)).
  apply: funext=> r; exact: instrument_action.
exact: (all_routes_safe CQMass.countable_mass_laws PhysicalInstance.subsystem_laws
  o c (build_state m rho) P).
Qed.

Theorem instrument_summable o c m output :
  summable (fun r => if instrument o c m r is Some op
    then channel_at output op else 0).
Proof.
apply: channel_family_summable.
apply: instrument_safe; exact: is_psdlf.
Qed.

Theorem operational_denotational o c input rho output :
  operational o c input rho output = denote o c input output rho.
Proof.
rewrite /denote (@aggregate_apply _ input (instrument o c input) output rho
  (instrument_summable o c input output)) /operational.
apply: cqstate.eq_sum=> r.
rewrite -instrument_action /apply_branch.
by case: (instrument o c input r).
Qed.

Theorem denotation_cp o c input output :
  denote o c input output \is cpmap.
Proof.
apply: aggregate_channel_positive; exact: instrument_summable.
Qed.

Theorem denotation_linear o c input output :
  linear (denote o c input output).
Proof.
exact: superop_is_linear.
Qed.

Theorem kernel_mass o c input rho xs : rho \is psdlf -> List.NoDup xs ->
  finite_mass (fun output => denote o c input output rho) xs <= \Tr rho.
Proof.
move=> P unique.
have -> : (fun output => denote o c input output rho) =
  aggregate_state (fun r => eval_route r o c (build_state input rho)).
  apply: functional_extensionality_dep=> output; symmetry; exact: operational_denotational.
apply: CQAggregation.aggregate_mass_bound unique.
exact: (all_routes_safe CQMass.countable_mass_laws PhysicalInstance.subsystem_laws
  o c (build_state input rho) P).
Qed.

Definition run_state o c input rho (P : rho \is psdlf) (B : \Tr rho <= 1) :
    CQAggregation.CQState :=
  CQAggregation.of_branches
    (all_routes_safe CQMass.countable_mass_laws PhysicalInstance.subsystem_laws
      o c (build_state input rho) P) B.

Arguments run_state o c input rho P B : clear implicits.

Theorem run_state_denote o c input rho P B output :
  density (run_state o c input rho P B) output = denote o c input output rho.
Proof.
exact: operational_denotational.
Qed.

End CQDenotation.

Module CQProcedures.
Import CQState CQAggregation CQExecution CQDenotation.

Definition ReturnBranch input := option (Channel input * Value).

Definition finish_proc p before after : ReturnBranch after :=
  take value <- typed_value (proc_result p) (owner_name p) (build_state after 0)
    (proc_return p) in
  option_map (fun branch => (branch, Box value)) (restore before after).

Definition follow_return input (b : Branch input)
    (next : forall n, ReturnBranch n) : ReturnBranch input :=
  match b with
  | None => None
  | Some (existT n E) => match next n with
    | Some (existT k F, value) => Some (existT _ k (CPMap.clone _ _ (F :o E) _), value)
    | None => None end end.

Definition procedure_instrument p args views input r : ReturnBranch input :=
  follow_return (entry p args views input)
    (fun begin => follow_return (proc_body_instrument p begin r) (finish_proc p input)).

Definition result_at output (value : Value) input (b : Channel input * Value) :
    'SO(Space input, Space output) :=
  if excluded_middle_informative (snd b = value) then channel_at output (fst b) else 0.

Definition denote_proc p args views input output value : 'SO(Space input, Space output) :=
  sum (fun r => if procedure_instrument p args views input r is Some b
    then result_at output value b else 0).

Definition result_state_at output (value : Value)
  (result : State * Value) : 'End(Space output) :=
  if excluded_middle_informative (snd result = value) then state_at output (fst result) else 0.

Definition operational_proc p args views input rho output value :=
  sum (fun r => if run_proc r p args views (build_state input rho) is Some result
    then result_state_at output value result else 0).

Arguments operational_proc p args views input rho output value : clear implicits.

Definition apply_return input (rho : 'End(Space input)) (result : ReturnBranch input) :=
  option_map (fun b => (CQState.apply_channel rho (fst b), snd b)) result.

Lemma follow_return_simulation input rho (b : Branch input) next f :
  (forall n sigma, apply_return sigma (next n) = f (build_state n sigma)) ->
  apply_return rho (follow_return b next) = bind (apply_branch rho b) f.
Proof.
move=> H; case: b=> [[n E]|] //=.
rewrite -H /apply_return /follow_return.
case: (next n)=> [[[k F] v]|] //=.
by rewrite /CQState.apply_channel comp_soE.
Qed.

Lemma finish_proc_action p before after rho sigma :
  apply_return rho (finish_proc p before after) =
  (take x <- typed_value (proc_result p) (owner_name p) (build_state after rho)
    (proc_return p) in
    take final <- return_to (build_state before sigma) (build_state after rho) in
    Some (final, Box x)).
Proof.
rewrite (@typed_build (proc_result p) (owner_name p) after (proc_return p) rho).
rewrite /finish_proc; case: typed_value=> [x|] //=.
rewrite -(@restoreE before after rho sigma) /apply_return /apply_branch.
by case: (restore before after)=> [[n E]|].
Qed.

Lemma body_action r p input rho :
  apply_branch rho (proc_body_instrument p input r) =
  eval_route r (owner_name p) (proc_body p) (build_state input rho).
Proof.
rewrite /proc_body_instrument.
by rewrite instrument_execution route_channelE.
Qed.

Theorem procedure_action r p args views input rho :
  apply_return rho (procedure_instrument p args views input r) =
  run_proc r p args views (build_state input rho).
Proof.
rewrite /procedure_instrument /run_proc.
erewrite follow_return_simulation.
- rewrite entryE; reflexivity.
- intros begin sigma.
  erewrite follow_return_simulation.
  + rewrite body_action; reflexivity.
  + intros done tau.
    exact (@finish_proc_action p input done tau rho).
Qed.

Arguments procedure_action r p args views input rho : clear implicits.

Lemma result_at_apply input output value (b : Channel input * Value) rho :
  result_at output value b rho =
  result_state_at output value (CQState.apply_channel rho (fst b), snd b).
Proof.
rewrite /result_at /result_state_at /=.
case: (excluded_middle_informative (snd b = value))=> h; first exact: channel_at_apply.
by rewrite soE.
Qed.

Lemma result_at_cp input output value (b : Channel input * Value) :
  result_at output value b \is cpmap.
Proof.
rewrite /result_at; case: (excluded_middle_informative (snd b = value))=> h.
- exact: channel_at_cp.
- exact: is_cpmap.
Qed.

Lemma procedure_safe p args views input rho : rho \is psdlf ->
  safe_family (\Tr rho)
    (fun r => option_map fst (apply_return rho (procedure_instrument p args views input r))).
Proof.
move=> P.
have E : (fun r => option_map fst (apply_return rho
  (procedure_instrument p args views input r))) =
  (fun r => option_map fst (run_proc r p args views (build_state input rho))).
  apply: funext=> r; by rewrite procedure_action.
rewrite E.
exact: (procedure_routes_safe p args views (build_state input rho) P).
Qed.

Lemma result_trace_bound input output value (b : Channel input * Value) rho :
  admissible (CQState.apply_channel rho (fst b)) ->
  \Tr (result_at output value b rho) <= mass (CQState.apply_channel rho (fst b)).
Proof.
move=> P; rewrite result_at_apply /result_state_at /=.
case: (excluded_middle_informative (snd b = value))=> h.
- exact: (andP (state_at_trace_bound output P)).2.
- by rewrite linear0; exact: positive_weight.
Qed.

Lemma return_summable x (A : Route -> ReturnBranch x) y v :
  safe_family (\Tr (\1 : 'End(Space x))) (fun t =>
    option_map fst (apply_return (\1 : 'End(Space x)) (A t))) ->
  summable (fun t => if A t is Some b then result_at y v b else 0).
Proof.
move=> [P [_ B]]; apply: Kernels.cp_trace_summable.
- move=> r; case: (A r)=> [b|]; [exact: result_at_cp |exact: is_cpmap].
- move=> F; apply: (le_trans _ (B F)); rewrite /psum.
  apply: ler_sum=> r _.
  case E: (A (val r))=> [b|] /=.
  + have Pos := P (val r) (CQState.apply_channel (\1 : 'End(Space x)) (fst b)).
    rewrite E /apply_return /= in Pos.
    exact: result_trace_bound (Pos erefl).
  + by rewrite /apply_return /= soE linear0.
Qed.

Theorem procedure_summable p args views input output value :
  summable (fun r => if procedure_instrument p args views input r is Some b
    then result_at output value b else 0).
Proof.
apply: return_summable; apply: procedure_safe; exact: is_psdlf.
Qed.

Theorem procedure_operational_denotational p args views input rho output value :
  operational_proc p args views input rho output value =
  denote_proc p args views input output value rho.
Proof.
rewrite /denote_proc Kernels.sum_apply.
- exact: procedure_summable.
- rewrite /operational_proc.
  apply: cqstate.eq_sum=> r; rewrite -procedure_action.
  case: (procedure_instrument p args views input r)=> [b|] /=.
  + symmetry; exact: result_at_apply.
  + by rewrite soE.
Qed.

Theorem procedure_denotation_cp p args views input output value :
  denote_proc p args views input output value \is cpmap.
Proof.
rewrite -geso0_cpE /denote_proc.
apply: lim_gev_near; first exact: norm_bounded_cvg
  (procedure_summable p args views input output value).
near=> F; apply: sumv_ge0=> r _.
case: (procedure_instrument p args views input (val r))=> [b|] /=.
- by rewrite geso0_cpE result_at_cp.
- exact: lexx.
Unshelve.
end_near.
Qed.

Theorem procedure_denotation_linear p args views input output value :
  linear (denote_proc p args views input output value).
Proof.
exact: superop_is_linear.
Qed.

Lemma layout_equal a b : layout_eqb a b -> a = b.
Proof.
elim: a b=> [|[r t] a IH] [|[s u] b] //=.
move=> /andP [/andP [rs /eqP tu] ab].
have E : r = s := proj1 (root_eqb_spec r s) rs.
by rewrite E tu (IH _ ab).
Qed.

Lemma close_layout L target (rho : Density L) h :
  @close_prefix target L rho = Some h -> projT1 h = target.
Proof.
revert rho; induction L as [|[r t] L IH]; intro rho; cbn [close_prefix].
- destruct (layout_eqb target [::]) eqn:E; [|discriminate].
  intros [= <-]; symmetry; exact (layout_equal E).
- destruct (layout_eqb target ((r, t) :: L)) eqn:E; [|apply IH].
  intros [= <-]; symmetry; exact (layout_equal E).
Qed.

Lemma return_layout before after final :
  return_to before after = Some final -> projT1 (heap final) = projT1 (heap before).
Proof.
rewrite /return_to; case E: release_to=> [h|] //= [ <-] /=.
move: E; rewrite /release_to; case: (heap after)=> L rho.
exact: close_layout.
Qed.

Lemma procedure_layout r p args views s final value :
  run_proc r p args views s = Some (final, value) ->
  projT1 (heap final) = projT1 (heap s).
Proof.
rewrite /run_proc; case: enter_proc=> [begin|] //=.
case: eval_route=> [done|] //=; case: typed_value=> [x|] //=.
case E: return_to=> [result|] //= [ <- _].
exact: return_layout E.
Qed.

Definition forget_channel input (branch : Channel input) : 'SO(Space input) :=
  match branch with existT output E =>
    match excluded_middle_informative (meta_layout output = meta_layout input) with
    | left e => eq_rect (meta_layout output)
      (fun L => 'SO(Space input, 'Ht (layout_type L))) E (meta_layout input) e
    | right _ => 0 end end.

Lemma forget_cp input (branch : Channel input) : forget_channel branch \is cpmap.
Proof.
case: branch=> output E; rewrite /forget_channel.
case: excluded_middle_informative=> [e|_]; last exact: is_cpmap.
case: output E e=> g l env L n E /= e; subst L.
exact: is_cpmap.
Qed.

Lemma forget_trace input output (E : 'CP(Space input, Space output)) rho :
  meta_layout output = meta_layout input ->
  \Tr (forget_channel (existT _ output E) rho) =
    mass (CQState.apply_channel rho (existT _ output E)).
Proof.
move=> H; rewrite /forget_channel.
case: excluded_middle_informative=> [e|N]; last by exfalso; apply: N.
case: output E e H=> g l env L n E /= e H; subst L.
reflexivity.
Qed.

Lemma instrument_layout r p args views input output E value :
  procedure_instrument p args views input r = Some (existT _ output E, value) ->
  meta_layout output = meta_layout input.
Proof.
move=> H.
have A := procedure_action r p args views input (0 : 'End(Space input)).
rewrite H /apply_return /CQState.apply_channel /= in A.
exact: (procedure_layout (esym A)).
Qed.

Definition event_branch input (event : Value -> bool)
  (result : Channel input * Value) : 'SO(Space input) :=
  if event (snd result) then forget_channel (fst result) else 0.

Definition event_kernel p args views input event : 'SO(Space input) :=
  sum (fun r => if procedure_instrument p args views input r is Some b
    then event_branch event b else 0).

Lemma event_branch_cp input event (b : Channel input * Value) : event_branch event b \is cpmap.
Proof.
rewrite /event_branch; case: event; [exact: forget_cp|exact: is_cpmap].
Qed.

Theorem event_summable p args views input event :
  summable (fun r => if procedure_instrument p args views input r is Some b
    then event_branch event b else 0).
Proof.
have [P [_ B]] := @procedure_safe p args views input (\1 : 'End(Space input)) (is_psdlf _).
apply: Kernels.cp_trace_summable.
- move=> r; case: (procedure_instrument p args views input r)=> [b|] /=.
  + exact: event_branch_cp.
  + exact: is_cpmap.
- move=> F; apply: (le_trans _ (B F)); rewrite /psum.
  apply: ler_sum=> r _; case E: (procedure_instrument p args views input (val r))=>
    [[[output op] value]|] /=.
  + have Pos := P (val r) (CQState.apply_channel (\1 : 'End(Space input)) (existT _ output op)).
    rewrite E /apply_return /= in Pos.
    rewrite /event_branch /=; case: (event value)=> /=.
    * rewrite forget_trace.
      -- exact: instrument_layout E.
      -- exact: lexx.
    * rewrite soE linear0.
      exact: positive_weight (Pos erefl).
  + by rewrite /apply_return /= soE linear0.
Qed.

Theorem event_kernel_cp p args views input event : event_kernel p args
  views input event \is cpmap.
Proof.
rewrite -geso0_cpE /event_kernel.
apply: lim_gev_near; first exact: norm_bounded_cvg (event_summable p args views input event).
near=> F; apply: sumv_ge0=> r _.
case: (procedure_instrument p args views input (val r))=> [b|] /=.
- by rewrite geso0_cpE event_branch_cp.
- exact: lexx.
Unshelve.
end_near.
Qed.

Theorem event_probability p args views input rho event :
  procedure_probability p args views (build_state input rho) event =
  \Tr (event_kernel p args views input event rho).
Proof.
have L : linear (fun E : 'SO(Space input) => \Tr (E rho)).
  by move=> a E F; rewrite !soE linearP.
rewrite /event_kernel (cqstate.cvg_linearP_sum L).
- exact: norm_bounded_cvg (event_summable p args views input event).
- rewrite /procedure_probability /route_sum.
  apply: cqstate.eq_sum=> r; rewrite -procedure_action.
  case E: (procedure_instrument p args views input r)=> [[[output op] value]|] /=.
  + rewrite E /event_branch /apply_return /=; case: (event value)=> /=.
    * symmetry; exact: (@forget_trace input output op rho (instrument_layout E)).
    * by rewrite soE linear0.
  + by rewrite E /apply_return /= soE linear0.
Qed.

End CQProcedures.

Module CQProbability.
Definition procedure_probability (p : Proc)
    (args : list Value) (views : list View) (s : State) (event : Value -> bool) :=
  \Tr (CQProcedures.event_kernel p args views
    (CQState.reify_state s) event (projT2 (heap s))).

Theorem procedure_probabilityE p args views s event :
  procedure_probability p args views s event =
  Execution.procedure_probability p args views s event.
Proof.
rewrite /procedure_probability -CQProcedures.event_probability.
by rewrite CQState.build_reify.
Qed.

Definition closed_probability (p : Proc)
    (g : GlobalsStore) (L : Layout) (event : Value -> bool) :=
  match initial_state g L with
  | Some s => procedure_probability p [] [] s event
  | None => 0 end.

Theorem closed_probabilityE p g L event :
  closed_probability p g L event = Execution.closed_probability p g L event.
Proof.
unfold closed_probability, Execution.closed_probability.
destruct (initial_state g L) as [s|].
- apply procedure_probabilityE.
- reflexivity.
Qed.

Definition expectation (p : Proc) (args : list Value)
    (views : list View) (s : State) (reward : Value -> hermitian.C) : hermitian.C :=
  sum (fun r : Route => match CQProcedures.procedure_instrument p args views
    (CQState.reify_state s) r return hermitian.C with
    | Some (channel, value) =>
      weight (heap (@CQState.apply_channel (CQState.reify_state s)
        (projT2 (heap s)) channel)) * reward value
    | None => 0 end).

Theorem expectationE p args views s reward :
  expectation p args views s reward =
  route_sum (fun r => run_proc r p args views s)
    (fun result => weight (heap (fst result)) * reward (snd result)).
Proof.
unfold expectation, route_sum; apply cqstate.eq_sum; intro r.
pose proof (CQProcedures.procedure_action r p args views
  (CQState.reify_state s) (projT2 (heap s))) as E.
rewrite CQState.build_reify in E.
rewrite -E; unfold CQProcedures.apply_return.
destruct (CQProcedures.procedure_instrument p args views (CQState.reify_state s) r)
  as [[channel value]|]; reflexivity.
Qed.

Definition closed_expectation (p : Proc)
    (g : GlobalsStore) (layout : Layout)
    (reward : Value -> hermitian.C) :=
  match initial_state g layout with Some s => expectation p [] [] s reward | None => 0 end.

End CQProbability.

Module CQComposition.
Import CQState CQAggregation CQDenotation.

Definition entry input output (branch : option (Channel input))
  : 'SO(Space input, Space output) :=
  if branch is Some op then channel_at output op else 0.

Definition follow_channel input (first : option (Channel input))
    (next : forall m, option (Channel m)) : option (Channel input) :=
  match first with
  | Some (existT middle E) =>
    match next middle with
    | Some (existT output F) => Some (existT _ output (CPMap.clone _ _ (F :o E) _))
    | None => None
    end
  | None => None
  end.

Lemma follow_entry input output (first : option (Channel input)) next :
  entry output (follow_channel first next) =
  match first with
  | Some (existT middle E) => entry output (next middle) :o E
  | None => 0
  end.
Proof.
case: first=> [[middle E]|] //=; case: (next middle)=> [[target F]|] /=.
- rewrite /entry /channel_at.
  case: excluded_middle_informative=> [e|_]; first by subst output.
  by rewrite comp_so0l.
- by rewrite /entry comp_so0l.
Qed.

Definition pair_run (I J : choiceType) input (a : I -> option (Channel input))
    (b : forall m, J -> option (Channel m)) (ij : I * J) :=
  follow_channel (a ij.1) (fun m => b m ij.2).

Definition after_first (I : choiceType) input (a : I -> option (Channel input))
    (K : Kernel) output : 'SO(Space input, Space output) :=
  sum (fun i => match a i with
    | Some (existT middle E) => K middle output :o E
    | None => 0
    end).

Lemma sum_postcompose (I : choiceType) (U V W : chsType)
    (f : I -> 'SO(V, W)) (E : 'SO(U, V)) :
  summable f -> sum (fun i => f i :o E) = sum f :o E.
Proof.
move=> H; symmetry.
have L : linear (fun F : 'SO(V, W) => F :o E) := linear_compr_so E.
exact: (cqstate.cvg_linearP_sum L (norm_bounded_cvg H)).
Qed.

Theorem kernel_sequence (I J : choiceType) input
    (a : I -> option (Channel input)) (b : forall m, J -> option (Channel m)) output :
  summable (fun ij => entry output (pair_run a b ij)) ->
  (forall m, summable (fun j => entry output (b m j))) ->
  aggregate_channel (pair_run a b) output =
  after_first a (fun m n => aggregate_channel (b m) n) output.
Proof.
move=> pair_sum rows; rewrite /aggregate_channel.
rewrite (coupling.sum_curry pair_sum) /after_first.
apply: cqstate.eq_sum=> i.
have E j : entry output (pair_run a b (i, j)) =
  match a i with
  | Some (existT middle E) => entry output (b middle j) :o E
  | None => 0
  end by exact: follow_entry.
transitivity (sum (fun j => match a i with
  | Some (existT middle E) => entry output (b middle j) :o E
  | None => 0
  end)); first exact: cqstate.eq_sum E.
case: (a i)=> [[middle F]|] /=; last exact: summable_sum_cst0.
exact: sum_postcompose (rows middle).
Qed.

Definition route_pair (p : Route * Route) := ThenDo p.1 p.2.

Definition route_split r := if r is ThenDo a b then Some (a, b) else None.

Lemma route_pairK : pcancel route_pair route_split.
Proof.
by case.
Qed.

Lemma route_splitK : ocancel route_split route_pair.
Proof.
by case.
Qed.

Definition sequence_run input (a : Route -> option (Channel input))
    (b : forall m, Route -> option (Channel m)) (r : Route) :=
  if r is ThenDo x y then follow_channel (a x) (fun m => b m y) else None.

Lemma sequence_pair_summable input (a : Route -> option (Channel input))
    (b : forall m, Route -> option (Channel m)) output :
  summable (fun r => entry output (sequence_run a b r)) ->
  summable (fun ij => entry output (pair_run a b ij)).
Proof.
move=> H.
have zero r : route_split r = None -> entry output (sequence_run a b r) = 0 by case: r.
exact: (proj2 (cqstate.reindex_summableP route_pairK route_splitK zero) H).
Qed.

Lemma sequence_reindex input (a : Route -> option (Channel input))
    (b : forall m, Route -> option (Channel m)) output :
  summable (fun ij => entry output (pair_run a b ij)) ->
  aggregate_channel (sequence_run a b) output = aggregate_channel (pair_run a b) output.
Proof.
move=> H; apply: (cqstate.sum_reindex route_pairK route_splitK).
- by case.
- exact H.
Qed.

Theorem route_kernel_sequence input (a : Route -> option (Channel input))
    (b : forall m, Route -> option (Channel m)) output :
  summable (fun ij => entry output (pair_run a b ij)) ->
  (forall m, summable (fun j => entry output (b m j))) ->
  aggregate_channel (sequence_run a b) output =
  after_first a (fun m n => aggregate_channel (b m) n) output.
Proof.
move=> H rows; rewrite sequence_reindex //; exact: kernel_sequence H rows.
Qed.

Theorem route_kernel_sequence_from_sum input (a : Route -> option (Channel input))
    (b : forall m, Route -> option (Channel m)) output :
  summable (fun r => entry output (sequence_run a b r)) ->
  (forall m, summable (fun j => entry output (b m j))) ->
  aggregate_channel (sequence_run a b) output =
  after_first a (fun m n => aggregate_channel (b m) n) output.
Proof.
move=> H rows; exact: route_kernel_sequence (sequence_pair_summable H) rows.
Qed.

Definition target input (b : option (Channel input)) : option Metadata :=
  if b is Some (existT m _) then Some m else None.

Definition post input output (K : Kernel) (b : option (Channel input))
  : 'SO(Space input, Space output) :=
  if b is Some (existT m E) then K m output :o E else 0.

Lemma channel_at_self input output (E : 'CP(Space input, Space output)) :
  channel_at output (existT _ output E) = E.
Proof.
rewrite /channel_at; destruct (excluded_middle_informative (output = output)) as [e|h].
- by have -> : e = Logic.eq_refl _ := proof_irrelevance _ _ _.
- exfalso.
  exact: h erefl.
Qed.

Lemma channel_at_different input m n (E : 'CP(Space input, Space m)) :
  m <> n -> channel_at n (existT _ m E) = 0.
Proof.
by rewrite /channel_at; case: excluded_middle_informative.
Qed.

Lemma sum_precompose (I : choiceType) (U V W : chsType)
    (f : I -> 'SO(U, V)) (E : 'SO(V, W)) :
  summable f -> sum (fun i => E :o f i) = E :o sum f.
Proof.
move=> H; symmetry.
have L : linear (fun F : 'SO(U, V) => E :o F) := linear_comp_so E.
exact: (cqstate.cvg_linearP_sum L (norm_bounded_cvg H)).
Qed.

Section Labels.
Variable labels : nat -> option Metadata.

Definition represented m := exists n, labels n = Some m.

Definition representative m := epsilon (inhabits 0%N) (fun n => labels n = Some m).

Lemma representativeK m : represented m -> labels (representative m) = Some m.
Proof.
exact: epsilon_spec.
Qed.

Definition representative_at n :=
  match labels n with
  | Some m => if representative m == n then Some m else None
  | None => None
  end.

Lemma representative_atK m : represented m -> representative_at (representative m) = Some m.
Proof.
move=> H; by rewrite /representative_at (representativeK H) eqxx.
Qed.

Lemma representative_at_valid n m : representative_at n = Some m -> representative m = n.
Proof.
rewrite /representative_at; case E: (labels n)=> [k|] //.
case: eqP=> // e [ <-].
exact e.
Qed.

Lemma representative_at_label n m : representative_at n = Some m -> labels n = Some m.
Proof.
rewrite /representative_at; case E: (labels n)=> [k|] //; case: eqP=> // _ [ <-]; exact E.
Qed.

Definition branch_key input (b : option (Channel input)) :=
  if b is Some (existT m _) then representative m else 0%N.

Lemma post_group input output (K : Kernel) (b : option (Channel input)) n :
  (forall m, target b = Some m -> represented m) ->
  cqstate.sunit_def (branch_key b) (post output K b) n =
  match representative_at n with
  | Some m => K m output :o entry m b
  | None => 0
  end.
Proof.
case: b=> [[m E]|] support.
- have R : represented m := support m erefl.
  rewrite /branch_key /post /cqstate.sunit_def.
  case H: (representative_at n)=> [k|].
  + have valid := representative_at_valid H.
    case: eqP=> [equal|different].
    * have labeln : labels n = Some m by rewrite equal (representativeK R).
      have mk : m = k by move: (representative_at_label H); rewrite labeln; case.
      subst k.
      by rewrite /entry channel_at_self.
    * have mk : m <> k by move=> e; apply: different; rewrite e valid.
      by rewrite /entry (channel_at_different E mk) comp_so0r.
  + case: eqP=> [equal|_]; last by [].
    move: H; rewrite equal (representative_atK R).
    discriminate.
- rewrite /branch_key /post /entry /cqstate.sunit_def.
  case: eqP; case: representative_at=> [m|] //=; by rewrite comp_so0r.
Qed.

Lemma regroup (I : choiceType) input output (a : I -> option (Channel input)) (K : Kernel) :
  (forall i m, target (a i) = Some m -> represented m) ->
  (forall m, summable (fun i => entry m (a i))) ->
  summable (fun i => post output K (a i)) ->
  after_first a K output = sum (fun n => match representative_at n with
    | Some m => K m output :o aggregate_channel a m
    | None => 0
    end).
Proof.
move=> support rows post_sum.
rewrite /after_first -(cqstate.sdlet_sum (fun i => branch_key (a i)) (Summable.build post_sum)).
apply: cqstate.eq_sum=> n; rewrite /cqstate.sdlet_def.
transitivity (sum (fun i => match representative_at n with
  | Some m => K m output :o entry m (a i)
  | None => 0
  end)).
- apply: cqstate.eq_sum=> i.
  exact: post_group (support i).
- case: representative_at=> [m|] /=; last exact: summable_sum_cst0.
  exact: sum_precompose (rows m).
Qed.

Theorem extensional_on_labels (I J : choiceType) input output
    (a : I -> option (Channel input)) (b : J -> option (Channel input)) (K : Kernel) :
  (forall i m, target (a i) = Some m -> represented m) ->
  (forall i m, target (b i) = Some m -> represented m) ->
  (forall m, summable (fun i => entry m (a i))) ->
  (forall m, summable (fun i => entry m (b i))) ->
  summable (fun i => post output K (a i)) ->
  summable (fun i => post output K (b i)) ->
  (forall m, aggregate_channel a m = aggregate_channel b m) ->
  after_first a K output = after_first b K output.
Proof.
move=> sa sb ra rb pa pb same; rewrite (regroup sa ra pa) (regroup sb rb pb).
apply: cqstate.eq_sum=> n; case: representative_at=> [m|] //=.
by rewrite same.
Qed.

End Labels.

Section CommonLabels.
Variables (I J : countType) (input : Metadata)
  (a : I -> option (Channel input)) (b : J -> option (Channel input)).

Definition combined : countType := Countable.clone (I + J)%type _.

Definition common_labels n : option Metadata :=
  match @choice.unpickle combined n with
  | Some (inl i) => target (a i)
  | Some (inr j) => target (b j)
  | None => None
  end.

Lemma common_left i m : target (a i) = Some m -> represented common_labels m.
Proof.
move=> H; exists (@choice.pickle combined (inl i)).
by rewrite /common_labels choice.pickleK H.
Qed.

Lemma common_right j m : target (b j) = Some m -> represented common_labels m.
Proof.
move=> H; exists (@choice.pickle combined (inr j)).
by rewrite /common_labels choice.pickleK H.
Qed.

Theorem after_first_extensional output (K : Kernel) :
  (forall m, summable (fun i => entry m (a i))) ->
  (forall m, summable (fun j => entry m (b j))) ->
  summable (fun i => post output K (a i)) ->
  summable (fun j => post output K (b j)) ->
  (forall m, aggregate_channel a m = aggregate_channel b m) ->
  after_first a K output = after_first b K output.
Proof.
move=> ra rb pa pb same.
exact: (@extensional_on_labels common_labels I J input output a b K
  common_left common_right ra rb pa pb same).
Qed.

End CommonLabels.

Lemma post_row (I J : choiceType) input output (a : I -> option (Channel input))
    (b : forall m, J -> option (Channel m)) i :
  (forall m, summable (fun j => entry output (b m j))) ->
  sum (fun j => entry output (pair_run a b (i, j))) =
  post output (fun m n => aggregate_channel (b m) n) (a i).
Proof.
move=> rows.
transitivity (sum (fun j => match a i with
  | Some (existT middle E) => entry output (b middle j) :o E
  | None => 0
  end)).
- apply: cqstate.eq_sum=> j.
  exact: follow_entry.
- case: (a i)=> [[middle E]|] /=; last exact: summable_sum_cst0.
  exact: sum_postcompose (rows middle).
Qed.

Lemma post_summable (I J : choiceType) input output (a : I -> option (Channel input))
    (b : forall m, J -> option (Channel m)) :
  summable (fun ij => entry output (pair_run a b ij)) ->
  (forall m, summable (fun j => entry output (b m j))) ->
  summable (fun i => post output (fun m n => aggregate_channel (b m) n) (a i)).
Proof.
move=> pair_sum rows; have H := proj2 (coupling.summable_curry pair_sum).
have E : (fun i => post output (fun m n => aggregate_channel (b m) n) (a i)) =
  (fun i => sum (fun j => entry output (pair_run a b (i, j)))).
  apply/funext=> i; symmetry.
  exact: post_row rows.
by rewrite E.
Qed.

Theorem route_sequence_extensional input output
    (a a' : Route -> option (Channel input))
    (tail : forall m, Route -> option (Channel m)) :
  (forall m, summable (fun i => entry m (a i))) ->
  (forall m, summable (fun i => entry m (a' i))) ->
  (forall m, summable (fun j => entry output (tail m j))) ->
  summable (fun r => entry output (sequence_run a tail r)) ->
  summable (fun r => entry output (sequence_run a' tail r)) ->
  (forall m, aggregate_channel a m = aggregate_channel a' m) ->
  aggregate_channel (sequence_run a tail) output =
  aggregate_channel (sequence_run a' tail) output.
Proof.
move=> ra ra' rt sa sa' same.
rewrite (route_kernel_sequence_from_sum sa rt) (route_kernel_sequence_from_sum sa' rt).
apply: after_first_extensional=> //.
- exact: post_summable (sequence_pair_summable sa) rt.
- exact: post_summable (sequence_pair_summable sa') rt.
Qed.

Theorem sequence_kernel o a b input output :
  denote o (CSeq a b) input output =
  after_first (instrument o a input) (denote o b) output.
Proof.
rewrite /denote instrument_sequence.
change (aggregate_channel
  (sequence_run (instrument o a input) (instrument o b)) output =
  after_first (instrument o a input) (denote o b) output).
apply: route_kernel_sequence_from_sum.
- have H := instrument_summable o (CSeq a b) input output.
  by rewrite instrument_sequence in H.
- move=> middle.
  exact: instrument_summable.
Qed.

Theorem semantic_sequence_congruent o a a' b b' :
  (forall input output, denote o a input output = denote o a' input output) ->
  (forall input output, denote o b input output = denote o b' input output) ->
  forall input output,
    denote o (CSeq a b) input output = denote o (CSeq a' b') input output.
Proof.
move=> first_equal second_equal input output.
transitivity (denote o (CSeq a' b) input output).
- rewrite /denote !instrument_sequence.
  change (aggregate_channel
    (sequence_run (instrument o a input) (instrument o b)) output =
    aggregate_channel
    (sequence_run (instrument o a' input) (instrument o b)) output).
  apply: route_sequence_extensional.
  + move=> middle.
    exact: instrument_summable.
  + move=> middle.
    exact: instrument_summable.
  + move=> middle.
    exact: instrument_summable.
  + have H := instrument_summable o (CSeq a b) input output.
    by rewrite instrument_sequence in H.
  + have H := instrument_summable o (CSeq a' b) input output.
    by rewrite instrument_sequence in H.
  + exact: first_equal input.
- rewrite !sequence_kernel /after_first.
  apply: cqstate.eq_sum=> r; case: (instrument o a' input r)=> [[middle E]|] //=.
  by rewrite second_equal.
Qed.

Definition labels (d : CQAggregation.CQState) : nat -> option Metadata :=
  epsilon (inhabits (fun _ : nat => @None Metadata))
    (fun enumerate => forall m, density d m <> 0 -> exists n, enumerate n = Some m).

Lemma labels_complete d m : density d m <> 0 -> exists n, labels d n = Some m.
Proof.
exact: (epsilon_spec _ _ (density_support d) m).
Qed.

Definition input_label d := representative_at (labels d).

Lemma input_label_injective d : PartialInjection (input_label d).
Proof.
move=> n k m hn hk.
have en := representative_at_valid hn.
have ek := representative_at_valid hk.
by rewrite -en -ek.
Qed.

Lemma input_label_complete d m : density d m <> 0 -> exists n, input_label d n = Some m.
Proof.
move=> nz; exists (representative (labels d) m).
exact: representative_atK (labels_complete nz).
Qed.

Definition input_run d n : option State :=
  match input_label d n with
  | Some m => Some (build_state m (density d m))
  | None => None
  end.

Fixpoint selected d (xs : list nat) : list Metadata :=
  match xs with
  | [] => []
  | n :: tail => match input_label d n with Some m => m :: selected d tail | None =>
    selected d tail end
  end.

Lemma selected_member d xs m : List.In m (selected d xs) ->
  exists n, List.In n xs /\ input_label d n = Some m.
Proof.
elim: xs=> [|n xs IH] //=; case E: (input_label d n)=> [k|] /=.
- move=> [equal|later].
  + exists n; split; first by left.
    by rewrite -equal.
  + move: (IH later)=> [j [hj Ej]]; exists j; split=> //; by right.
- move=> H; move: (IH H)=> [j [hj Ej]]; exists j; split=> //; by right.
Qed.

Lemma selected_unique d xs : List.NoDup xs -> List.NoDup (selected d xs).
Proof.
move=> ND; induction ND as [|n xs outside unique IH]; first constructor.
simpl.
case E: (input_label d n)=> [m|]; last exact IH.
constructor=> // inside.
move: (selected_member inside)=> [k [kin Ek]].
have nk := input_label_injective E Ek.
apply: outside.
by rewrite nk.
Qed.

Lemma nat_member (n : nat) (xs : list nat) : List.In n xs -> n \in xs.
Proof.
elim: xs=> [|k xs IH] //= [e|inside].
- subst k.
  by rewrite inE eqxx.
- by rewrite inE (IH inside) orbT.
Qed.

Lemma nat_unique (xs : list nat) : uniq xs -> List.NoDup xs.
Proof.
elim: xs=> [|n xs IH]; first by constructor.
move=> /andP[outside unique]; constructor; last exact: IH.
move=> /nat_member H.
by move: outside; rewrite H.
Qed.

Lemma selected_mass d xs :
  finite_mass (density d) (selected d xs) = \sum_(n <- xs) result_mass (input_run d n).
Proof.
elim: xs=> [|n xs IH]; first by rewrite big_nil.
rewrite big_cons /selected -/selected.
case E: (input_label d n)=> [m|].
- change (\Tr (density d m) + finite_mass (density d) (selected d xs) =
    result_mass (input_run d n) + \sum_(k <- xs) result_mass (input_run d k)).
  rewrite IH /input_run E /=.
  reflexivity.
- by rewrite IH /input_run E /= add0r.
Qed.

Theorem input_safe d : safe_family 1 (input_run d).
Proof.
split.
- move=> n s; rewrite /input_run; case: input_label=> [m|] //= [ <-].
  exact: density_positive.
- split.
  + move=> n; rewrite /input_run; case: input_label=> [m|] /=; last exact: lexx.
    exact: psdlf_trlf (density_positive d m).
  + move=> A; rewrite psum_seq_fsetE -(selected_mass d).
    apply: density_mass; apply: selected_unique; apply: nat_unique; exact: fset_uniq.
Qed.

Theorem input_reconstruct d output : aggregate_state (input_run d) output = density d output.
Proof.
case: (ClassicalDescription.excluded_middle_informative (density d output = 0))=>
  [zero|nonzero].
- rewrite /aggregate_state zero.
  transitivity (sum (fun _ : nat => (0 : 'End(Space output)))); last exact: summable_sum_cst0.
  apply: cqstate.eq_sum=> n; rewrite /input_run.
  case E: (input_label d n)=> [m|] //=.
  case: (ClassicalDescription.excluded_middle_informative (m = output))=> [->|different].
  + by rewrite state_at_build zero.
  + apply: state_at_other.
    by rewrite reify_build.
- move: (input_label_complete nonzero)=> [n0 H0].
  rewrite /aggregate_state.
  transitivity (sum (cqstate.sunit_def n0 (density d output))); last exact: cqstate.sunit_sum.
  apply: cqstate.eq_sum=> n; rewrite /cqstate.sunit_def /input_run.
  case: eqP=> [->|different]; first by rewrite H0 state_at_build.
  case E: (input_label d n)=> [m|] //=.
  apply: state_at_other; rewrite reify_build=> equal; subst m.
  exact: different (input_label_injective E H0).
Qed.

Definition apply_kernel (K : Kernel) (d : CQAggregation.CQState) : RawState :=
  fun output => sum (fun n => match input_label d n with
    | Some input => K input output (density d input)
    | None => 0
    end).

Theorem apply_kernel_extensional (K K' : Kernel) d :
  (forall input output, K input output = K' input output) ->
  apply_kernel K d = apply_kernel K' d.
Proof.
move=> same; apply: functional_extensionality_dep=> output.
apply: cqstate.eq_sum=> n; case: (input_label d n)=> [input|] //=.
by rewrite same.
Qed.

Theorem apply_kernel_state_extensional (K : Kernel) d e :
  (forall m, density d m = density e m) -> apply_kernel K d = apply_kernel K e.
Proof.
move=> same.
have raw : density d = density e by apply: functional_extensionality_dep.
have selected_same : input_label d = input_label e by rewrite /input_label /labels raw.
apply: functional_extensionality_dep=> output; rewrite /apply_kernel selected_same.
apply: cqstate.eq_sum=> n; case: (input_label e n)=> [input|] //=.
by rewrite same.
Qed.

Definition mixed_run o c d (nr : nat * Route) :=
  bind (input_run d nr.1) (fun s => eval_route nr.2 o c s).

Lemma mixed_safe o c d : safe_family 1 (mixed_run o c d).
Proof.
rewrite /mixed_run.
apply (@product_family CQMass.countable_mass_laws (Choice.clone nat _) (Choice.clone Route _)
  1 (input_run d) (fun s r => eval_route r o c s) (input_safe d)).
move=> s P.
exact: (all_routes_safe CQMass.countable_mass_laws PhysicalInstance.subsystem_laws o c s P).
Qed.

Definition mixed_state o c d : CQAggregation.CQState :=
  CQAggregation.of_branches (mixed_safe o c d) (lexx 1).

Definition mixed_operational o c d : RawState := aggregate_state (mixed_run o c d).

Theorem mixed_operational_denotational o c d output :
  mixed_operational o c d output = apply_kernel (denote o c) d output.
Proof.
rewrite /mixed_operational /aggregate_state.
have H := state_family_summable output (mixed_safe o c d).
rewrite (coupling.sum_curry H) /apply_kernel.
apply: cqstate.eq_sum=> n; rewrite /mixed_run /input_run /=.
case E: (input_label d n)=> [input|] /=; last exact: summable_sum_cst0.
exact: operational_denotational.
Qed.

Theorem mixed_state_denote o c d output :
  density (mixed_state o c d) output = apply_kernel (denote o c) d output.
Proof.
exact: mixed_operational_denotational.
Qed.

Theorem mixed_positive o c d output :
  apply_kernel (denote o c) d output \is psdlf.
Proof.
rewrite -mixed_state_denote.
exact: density_positive.
Qed.

Theorem mixed_mass o c d xs : List.NoDup xs ->
  finite_mass (apply_kernel (denote o c) d) xs <= 1.
Proof.
move=> unique.
have E : apply_kernel (denote o c) d = density (mixed_state o c d).
  apply: functional_extensionality_dep=> output; symmetry; exact: mixed_state_denote.
rewrite E.
exact: density_mass.
Qed.

Theorem mixed_support o c d : supported (apply_kernel (denote o c) d).
Proof.
have E : apply_kernel (denote o c) d = density (mixed_state o c d).
  apply: functional_extensionality_dep=> output; symmetry; exact: mixed_state_denote.
rewrite E.
exact: density_support.
Qed.

End CQComposition.

Module CQLimits.
Section Limits.
Context {I : choiceType} {R : realType} {C : extNumType R}
  {V : completeNormedModType C}.

Definition filtered (p : I -> bool) (f : I -> V) i := if p i then f i else 0.

Lemma filtered_summable p f : summable f -> summable (filtered p f).
Proof.
move=> /summableW [M HM]; apply: psum_ubounded_summable; exists M=> F.
apply: (le_trans _ (HM F)); rewrite /psum.
apply: ler_sum=> i _; rewrite /filtered /normf.
by case: (p (val i)); rewrite ?normr0 ?normr_ge0.
Qed.

Lemma filtered_sum_subtype p f : summable f ->
  sum (filtered p f) = sum (fun i : {i : I | p i} => f (val i)).
Proof.
move=> Sf.
pose h := fun i : {i : I | p i} => val i.
pose h' := fun i : I => if asboolP (p i) is ReflectT H
  then Some (exist (fun i : I => p i) i H) else None.
have hK : pcancel h h'.
  move=> [i Hi]; rewrite /h /h' /=; case: asboolP=> [H|//].
  by congr (Some _); apply/val_inj.
have h'K : ocancel h' h by move=> i; rewrite /h' /h; case: asboolP.
have Hz i : h' i = None -> filtered p f i = 0.
  rewrite /h' /filtered; case: asboolP=> [H|H] // _.
  by case E: (p i)=> //; exfalso; apply: H; rewrite E.
have Ss : summable (filtered p f \o h)%FUN.
  apply/(proj2 (reindex_summableP hK h'K Hz)); exact: filtered_summable Sf.
rewrite (sum_reindex hK h'K Hz Ss).
apply: eq_sum=> [[i Hi]]; by rewrite /comp /h /filtered /= Hi.
Qed.

Definition bounded (rank : I -> nat) (f : I -> V) n :=
  sum (filtered (fun i => (rank i <= n)%N) f).

Theorem bounded_rank_cvg rank f : summable f ->
  (bounded rank f @ \oo --> sum f)%classic.
Proof.
move=> Sf.
have E : bounded rank f =
  (fun n => sum (fun i : {i : I | (rank i < n.+1)%N} => f (val i))).
  apply/funext=> n; rewrite /bounded filtered_sum_subtype //.
rewrite E (@cvg_shiftS _
  (fun n => sum (fun i : {i : I | (rank i < n)%N} => f (val i)))) .
exact: summable_sigma_nat_cvg Sf.
Qed.

Theorem bounded_rank_lim rank f : summable f ->
  lim (bounded rank f @ \oo)%classic = sum f.
Proof.
move=> Sf; exact: (cvg_lim (@norm_hausdorff _ _) (bounded_rank_cvg rank Sf)).
Qed.

End Limits.
End CQLimits.

Module CQWhile.
Import CQState CQExecution CQDenotation CQComposition CQAggregation.

Lemma bounded_cp (I : choiceType) (U V : chsType)
    rank (f : I -> 'SO(U, V)) n :
  summable f -> (forall i, f i \is cpmap) -> CQLimits.bounded rank f n \is cpmap.
Proof.
move=> Sf H; apply: Kernels.sum_cp; first exact: CQLimits.filtered_summable Sf.
move=> i; rewrite /CQLimits.filtered; case: leq; first exact: H.
by rewrite cpmapE.
Qed.

Lemma bounded_mono (I : choiceType) (U V : chsType)
    rank (f : I -> 'SO(U, V)) n m :
  summable f -> (forall i, f i \is cpmap) -> (n <= m)%N ->
  CQLimits.bounded rank f n ⊑ CQLimits.bounded rank f m.
Proof.
move=> Sf H nm; apply: Kernels.sum_order;
  try exact: CQLimits.filtered_summable Sf.
move=> i; rewrite /CQLimits.filtered.
case En: (rank i <= n)%N; case Em: (rank i <= m)%N.
- exact: lexx.
- by move: (leq_trans En nm); rewrite Em.
- rewrite geso0_cpE; exact: H.
- exact: lexx.
Qed.

Lemma bounded_upper (I : choiceType) (U V : chsType)
    rank (f : I -> 'SO(U, V)) n :
  summable f -> (forall i, f i \is cpmap) ->
  CQLimits.bounded rank f n ⊑ sum f.
Proof.
move=> Sf H; apply: Kernels.sum_order.
- exact: CQLimits.filtered_summable Sf.
- exact: Sf.
- move=> i; rewrite /CQLimits.filtered; case: leq; first exact: lexx.
  rewrite geso0_cpE; exact: H.
Qed.

Fixpoint depth (r : Route) : nat := match r with ThenDo _ b => (depth b).+1 | _ => 1%N end.

Lemma follow_none input (b : Branch input) : follow b (fun _ => None) = None.
Proof.
by case: b=> [[m E]|].
Qed.

Lemma follow_boolean input (b : Branch input) next test :
  follow b (fun m => if test then next m else None) =
  if test then follow b next else None.
Proof.
by case: test=> //; rewrite follow_none.
Qed.

Lemma loop_cutoff r n o e body m :
  loop_iter n o e body m r = if (depth r <= n)%N then loop o e body r m else None.
Proof.
elim: n r m=> [|n IH] r m; first by case: r=> [|i|r|a b].
case: r=> [|i|r|a b] /=.
- by rewrite /loop_step; case: typed_value=> [[|]|].
- reflexivity.
- reflexivity.
- rewrite /loop_step ltnS.
  have E : (fun u => loop_iter n o e body u b) =
    (fun u => if (depth b <= n)%N then loop o e body b u else None).
    apply: functional_extensionality_dep=> u; exact: IH.
  rewrite E follow_boolean.
  by case: (typed_value bool o (build_state m 0) e)=> [[|]|]; case: (depth b <= n)%N.
Qed.

Lemma loop_unfold o e body m r :
  loop o e body r m = loop_step o e body (fun u s => loop o e body s u) m r.
Proof.
by case: r.
Qed.

Definition approximant n o e body input output :=
  aggregate_channel (fun r => loop_iter n o e (instrument o body) input r) output.

Lemma approximantE n o e body input output :
  approximant n o e body input output =
  CQLimits.bounded depth
    (fun r => if instrument o (CWhile e body) input r is Some op
      then channel_at output op else 0) n.
Proof.
rewrite /approximant /aggregate_channel /CQLimits.bounded.
apply: cqstate.eq_sum=> r; rewrite loop_cutoff /CQLimits.filtered instrument_while.
by case: leq.
Qed.

Theorem approximant_zero o e body input output :
  approximant 0 o e body input output = 0.
Proof.
rewrite /approximant /aggregate_channel; exact: summable_sum_cst0.
Qed.

Lemma loop_term_cp o e body input output r :
  (if instrument o (CWhile e body) input r is Some op
    then channel_at output op else 0) \is cpmap.
Proof.
case: (instrument o (CWhile e body) input r)=> [op|].
- exact: CQAggregation.channel_at_cp.
- by rewrite cpmapE.
Qed.

Theorem approximant_cp n o e body input output :
  approximant n o e body input output \is cpmap.
Proof.
rewrite approximantE; apply: bounded_cp.
- exact: instrument_summable.
- move=> r; exact: loop_term_cp.
Qed.

Theorem approximant_mono n m o e body input output : (n <= m)%N ->
  approximant n o e body input output ⊑ approximant m o e body input output.
Proof.
move=> nm; rewrite !approximantE; apply: bounded_mono.
- exact: instrument_summable.
- move=> r; exact: loop_term_cp.
- exact: nm.
Qed.

Theorem approximant_upper n o e body input output :
  approximant n o e body input output ⊑ denote o (CWhile e body) input output.
Proof.
rewrite approximantE; apply: bounded_upper.
- exact: instrument_summable.
- move=> r; exact: loop_term_cp.
Qed.

Theorem while_cvg o e body input output :
  ((fun n => approximant n o e body input output) @ \oo -->
    denote o (CWhile e body) input output)%classic.
Proof.
have -> : (fun n => approximant n o e body input output) =
  CQLimits.bounded depth (fun r => if instrument o (CWhile e body) input r is Some op
    then channel_at output op else 0) by apply: funext=> n; exact: approximantE.
apply: CQLimits.bounded_rank_cvg; exact: instrument_summable.
Qed.

Theorem while_limit o e body input output :
  lim ((fun n => approximant n o e body input output) @ \oo)%classic =
    denote o (CWhile e body) input output.
Proof.
have -> : (fun n => approximant n o e body input output) =
  CQLimits.bounded depth (fun r => if instrument o (CWhile e body) input r is Some op
    then channel_at output op else 0) by apply: funext=> n; exact: approximantE.
apply: CQLimits.bounded_rank_lim; exact: instrument_summable.
Qed.

Theorem while_least o e body input output upper :
  (forall n, approximant n o e body input output ⊑ upper) ->
  denote o (CWhile e body) input output ⊑ upper.
Proof.
move=> H; rewrite -while_limit.
apply: lim_lev.
- apply/cvg_ex; exists (denote o (CWhile e body) input output).
  exact: while_cvg.
- exact: H.
Qed.

Theorem while_least_upper_bound o e body input output upper :
  denote o (CWhile e body) input output ⊑ upper <->
  forall n, approximant n o e body input output ⊑ upper.
Proof.
split; last exact: while_least.
move=> H n; exact: (le_trans (approximant_upper n o e body input output) H).
Qed.

(* Each iteration closes its body's local scope before the continuation. *)
Definition scoped_body o body input r :=
  follow (instrument o body input r) (exit input).

Definition step o e body (K : Kernel) : Kernel := fun input output =>
  match typed_value bool o (build_state input 0) e with
  | Some true => after_first (scoped_body o body input) K output
  | Some false => CQComposition.entry output (skip input)
  | None => 0
  end.

Lemma continue_routes o e body input :
  typed_value bool o (build_state input 0) e = Some true ->
  instrument o (CWhile e body) input =
  sequence_run (scoped_body o body input) (instrument o (CWhile e body)).
Proof.
move=> test; apply: functional_extensionality=> r.
case: r=> [|i|r|a b];
  by rewrite /instrument /instrument_at /loop /sequence_run /scoped_body ?test.
Qed.

Lemma stop_kernel o e body input output :
  typed_value bool o (build_state input 0) e = Some false ->
  denote o (CWhile e body) input output = CQComposition.entry output (skip input).
Proof.
move=> test; rewrite /denote /aggregate_channel.
transitivity (sum (cqstate.sunit_def Atomic (CQComposition.entry output (skip input))));
  last exact: cqstate.sunit_sum.
apply: cqstate.eq_sum=> r.
case: r=> [|i|r|a b];
  by rewrite /instrument /instrument_at /loop ?test /cqstate.sunit_def /=.
Qed.

Lemma invalid_kernel o e body input output :
  typed_value bool o (build_state input 0) e = None ->
  denote o (CWhile e body) input output = 0.
Proof.
move=> test; rewrite /denote /aggregate_channel.
transitivity (sum (fun _ : Route => (0 : 'SO(Space input, Space output))));
  last exact: summable_sum_cst0.
apply: cqstate.eq_sum=> r; case: r=> [|i|r|a b];
  by rewrite /instrument /instrument_at /loop ?test.
Qed.

Theorem while_fixed_point o e body input output :
  denote o (CWhile e body) input output =
  step o e body (denote o (CWhile e body)) input output.
Proof.
rewrite /step; case test: (typed_value bool o (build_state input 0) e)=> [[|]|].
- have routes := continue_routes body test.
  rewrite /denote routes.
  apply: route_kernel_sequence_from_sum.
  + rewrite -routes.
    exact: instrument_summable.
  + move=> middle.
    exact: instrument_summable.
- exact: stop_kernel test.
- exact: invalid_kernel test.
Qed.

Theorem step_extensional o e body (K K' : Kernel) :
  (forall input output, K input output = K' input output) ->
  forall input output, step o e body K input output = step o e body K' input output.
Proof.
move=> same input output; rewrite /step.
case: typed_value=> [[|]|] //=; rewrite /after_first.
apply: cqstate.eq_sum=> r; case: (scoped_body o body input r)=> [[middle E]|] //=.
by rewrite same.
Qed.

(* Least pre-fixed point and closure of the loop step. *)
Lemma cutoff_summable n o e body input output :
  summable (fun r =>
    CQComposition.entry output (loop_iter n o e (instrument o body) input r)).
Proof.
pose f r := CQComposition.entry output (instrument o (CWhile e body) input r).
have E : (fun r => CQComposition.entry output (loop_iter n o e (instrument o body) input r)) =
  CQLimits.filtered (fun r => (depth r <= n)%N) f.
  apply: funext=> r; rewrite loop_cutoff /CQLimits.filtered /f instrument_while.
  by case: leq.
rewrite E.
apply: CQLimits.filtered_summable.
exact: instrument_summable.
Qed.

Lemma cutoff_continue n o e body input :
  typed_value bool o (build_state input 0) e = Some true ->
  loop_iter n.+1 o e (instrument o body) input =
  sequence_run (scoped_body o body input) (loop_iter n o e (instrument o body)).
Proof.
move=> H.
apply: funext=> r.
case: r=> [|i|r|x y];
  by rewrite /= /loop_step ?H.
Qed.

Theorem approximant_step n o e body input output :
  approximant n.+1 o e body input output =
  step o e body (approximant n o e body) input output.
Proof.
rewrite /step.
case H: typed_value=> [[|]|].
- rewrite /approximant (cutoff_continue n body H).
  apply: route_kernel_sequence_from_sum.
  + rewrite -(cutoff_continue n body H).
    exact: cutoff_summable.
  + move=> m.
    exact: cutoff_summable.
- rewrite /approximant /aggregate_channel.
  transitivity (sum (cqstate.sunit_def Atomic (CQComposition.entry output (skip input))));
    last exact: cqstate.sunit_sum.
  apply: cqstate.eq_sum=> r.
  case: r=> [|i|r|x y];
    by rewrite /= /loop_step ?H /cqstate.sunit_def.
- rewrite /approximant /aggregate_channel.
  transitivity (sum (fun _ : Route => (0 : 'SO(Space input, Space output))));
    last exact: summable_sum_cst0.
  apply: cqstate.eq_sum=> r.
  case: r=> [|i|r|x y]; by rewrite /= /loop_step ?H.
Qed.

Lemma scoped_safe o body input rho : rho \is psdlf ->
  safe_family (\Tr rho) (fun r => apply_branch rho (scoped_body o body input r)).
Proof.
move=> P.
pose s := build_state input rho.
have -> : (fun r => apply_branch rho (scoped_body o body input r)) =
  (fun r => bind (eval_route r o body s) (scope_exit s)).
  apply: funext=> r.
  exact: (@instrument_action (Nested r) o (CBlock body) input rho).
exact: (map_family CQMass.countable_mass_laws (scope_exit s)
  (all_routes_safe CQMass.countable_mass_laws PhysicalInstance.subsystem_laws o body s P)
  (exit_mass PhysicalInstance.subsystem_laws s)).
Qed.

Definition valid (K : CQState.Kernel) :=
  (forall input output, K input output \is cpmap) /\
  (forall input rho xs, rho \is psdlf -> NoDup xs ->
    finite_mass (fun output => K input output rho) xs <= \Tr rho).

Lemma denote_valid o c : valid (denote o c).
Proof.
split; first exact: denotation_cp.
move=> input rho xs P D.
exact: kernel_mass P D.
Qed.

Lemma valid_bound (K : CQState.Kernel) input output rho :
  valid K -> rho \is psdlf -> \Tr (K input output rho) <= \Tr rho.
Proof.
move=> [_ B] P.
have H := B input rho [output] P (NoDup_cons _ (fun h : In output [] => h) (NoDup_nil _)).
by rewrite /finite_mass /= addr0 in H.
Qed.

Lemma post_sum (K : CQState.Kernel) (A : Instrument) input output :
  Safe A -> valid K ->
  summable (fun r => post output K (A input r)).
Proof.
move=> H V.
have [_ [_ B]] := H input (\1 : 'End(Space input)) (is_psdlf _).
apply: (@Kernels.cp_trace_summable _ _ _ _ (\Tr (\1 : 'End(Space input)))).
- move=> r; case: (A input r)=> [[m E]|] /=; last exact: is_cpmap.
  rewrite cpmapE.
  apply: cqstate.comp_so_ge0; rewrite geso0_cpE.
  + exact: (proj1 V m output).
  + exact: is_cpmap.
- move=> F.
  apply: (le_trans _ (B F)); rewrite /psum.
  apply: ler_sum=> i _.
  case E: (A input (val i))=> [[m G]|] /=; last by rewrite soE linear0.
  rewrite soE.
  apply: (@valid_bound K m output _ V).
  exact: cp_psdP (is_psdlf _).
Qed.

Section Continuation.
Variable K : CQState.Kernel.
Hypothesis V : valid K.
Variables (A : Instrument) (input : Metadata).
Hypothesis H : Safe A.
Variable rho : 'End(Space input).
Hypothesis P : rho \is psdlf.

Definition part r j := post j K (A input r) rho.

Lemma part_bound xs r : NoDup xs ->
  0 <= finite_mass (part r) xs <=
  result_mass (apply_branch rho (A input r)).
Proof.
move=> D.
rewrite /part.
case: (A input r)=> [[m F]|] /=.
- have Q := cp_psdP F P.
  have E : (fun j => (K m j :o F) rho) = (fun j => K m j (F rho)).
    apply: functional_extensionality_dep=> j.
    exact: comp_soE.
  rewrite E.
  apply/andP; split; last exact: (proj2 V m _ xs Q D).
  clear D.
  elim: xs=> [|j xs IH] /=; first exact: lexx.
  apply: addr_ge0=> //.
  exact: psdlf_trlf (cp_psdP (CPMap_Build (proj1 V m j)) Q).
- have E : (fun j => (0 : 'SO(Space input, Space j)) rho) = (fun j => 0).
    apply: functional_extensionality_dep=> j.
    exact: abort_soE.
  by rewrite E finite_mass_zero lexx.
Qed.

Lemma part_sum xs : NoDup xs ->
  summable (fun r => finite_mass (part r) xs).
Proof.
move=> D.
apply: (scalar_dominated_summable (@H input rho P)).
move=> r.
exact: part_bound D.
Qed.

Lemma part_trace j :
  \Tr (after_first (A input) K j rho) =
  sum (fun r => \Tr (part r j)).
Proof.
have L : linear (fun E : 'SO(Space input, Space j) => \Tr (E rho)).
  by move=> a E F; rewrite !soE linearP.
exact: cqstate.cvg_linearP_sum L
  (norm_bounded_cvg (@post_sum K A input j H V)).
Qed.

Lemma part_mass xs : NoDup xs ->
  finite_mass (fun j => after_first (A input) K j rho) xs =
  sum (fun r => finite_mass (part r) xs).
Proof.
move=> D.
induction D as [|j xs N D IH]; first exact: esym summable_sum_cst0.
change (\Tr (after_first (A input) K j rho) +
  finite_mass (fun k => after_first (A input) K k rho) xs =
  sum (fun r => \Tr (part r j) + finite_mass (part r) xs)).
rewrite part_trace IH sum_add //.
- have L := part_sum (NoDup_cons _ (fun h : In j [] => h) (NoDup_nil _)).
  rewrite /finite_mass /= in L.
  have E : (fun r => \Tr (part r j) + 0) = (fun r => \Tr (part r j)).
    by apply: funext=> r; rewrite addr0.
  by rewrite E in L.
- exact: part_sum D.
Qed.

Lemma continuation_mass xs : NoDup xs ->
  finite_mass (fun j => after_first (A input) K j rho) xs <= \Tr rho.
Proof.
move=> D.
rewrite (part_mass D).
apply: etlim_le; first exact: norm_bounded_cvg (part_sum D).
move=> J.
apply: (le_trans _ (proj2 (proj2 (@H input rho P)) J)).
rewrite /psum.
apply: ler_sum=> r _.
exact: (andP (part_bound (val r) D)).2.
Qed.

End Continuation.

Lemma valid_summable (K : CQState.Kernel) o body input output : valid K ->
  summable (fun r => post output K (scoped_body o body input r)).
Proof.
move=> V.
apply: (@post_sum K (scoped_body o body) input output _ V).
move=> i rho P; exact: scoped_safe P.
Qed.

Definition below (K L : CQState.Kernel) := forall i j, K i j ⊑ L i j.

Lemma approximant_valid o e body n : valid (approximant n o e body).
Proof.
split; first exact: approximant_cp.
move=> input rho xs P D.
apply: (le_trans _ (@kernel_mass o (CWhile e body) input rho xs P D)).
clear D.
elim: xs=> [|m xs IH] //=.
apply: lerD; last exact: IH.
apply: lef_trlf.
apply: leso_preserve_order; [exact: approximant_upper|by rewrite -psdlfE].
Qed.

Lemma step_mono o e body K L :
  valid K -> valid L -> below K L -> below (step o e body K) (step o e body L).
Proof.
move=> V W B input output.
rewrite /step.
case: typed_value=> [[|]|]; try exact: lexx.
apply: (Kernels.sum_order (valid_summable _ _ _ _ V) (valid_summable _ _ _ _ W))=> r.
case: (scoped_body o body input r)=> [[m E]|] /=; last exact: lexx.
apply: cqstate.leso_comp; [| |exact: B |exact: lexx].
- rewrite geso0_cpE.
  exact: (proj1 V m output).
- rewrite geso0_cpE.
  exact: is_cpmap.
Qed.

Theorem least_prefixed o e body K :
  valid K -> below (step o e body K) K -> below (denote o (CWhile e body)) K.
Proof.
move=> V P i j.
apply: while_least=> n.
elim: n i j=> [|n IH] i j.
- rewrite approximant_zero geso0_cpE.
  exact: (proj1 V).
- rewrite approximant_step.
  exact: (le_trans (step_mono o e body (approximant_valid o e body n) V IH i j) (P i j)).
Qed.

Theorem while_lfp o e body :
  let W := denote o (CWhile e body) in
  valid W /\ step o e body W = W /\
  forall K, valid K -> below (step o e body K) K -> below W K.
Proof.
split; first exact: denote_valid.
split; last exact: least_prefixed.
apply: functional_extensionality_dep=> input.
apply: functional_extensionality_dep=> output.
symmetry.
exact: while_fixed_point.
Qed.

(* Closure of the space of kernels under the same step. The finite
   sum over outputs commutes with the sum over routes because its
   trace is bounded by the mass leaving the body. *)
Theorem step_valid o e body K : valid K -> valid (step o e body K).
Proof.
move=> V.
split.
- move=> i j.
  rewrite /step.
  case H: typed_value=> [[|]|].
  + apply: Kernels.sum_cp; first exact: valid_summable V.
    move=> r.
    case: (scoped_body o body i r)=> [[m F]|] /=; last exact: is_cpmap.
    rewrite cpmapE.
    apply: cqstate.comp_so_ge0; rewrite geso0_cpE.
    * exact: (proj1 V m j).
    * exact: is_cpmap.
  + rewrite -(stop_kernel body j H).
    exact: denotation_cp.
  + exact: is_cpmap.
- move=> i rho xs P D.
  case H: (typed_value bool o (build_state i 0) e)=> [[|]|].
  + rewrite /step H.
    apply: (@continuation_mass K V (scoped_body o body) i _ rho P xs D).
    move=> x sigma Hx; exact: scoped_safe Hx.
  + have E : step o e body K i = denote o (CWhile e body) i.
      apply: functional_extensionality_dep=> j.
      by rewrite /step H (stop_kernel body j H).
    rewrite E.
    exact: kernel_mass P D.
  + have E : step o e body K i = denote o (CWhile e body) i.
      apply: functional_extensionality_dep=> j.
      by rewrite /step H (invalid_kernel body j H).
    rewrite E.
    exact: kernel_mass P D.
Qed.

End CQWhile.

Module CQRecursion.
Import CQState CQExecution CQDenotation CQProcedures.

Definition Environment := Proc -> Instrument.

(* The recursive calls of this definition descend only into subcommands.
   In particular a call consults P once.  A loop uses the entire loop
   instrument for this P, independently of the procedure unfolding depth. *)
Fixpoint interpret (P : Environment) (o : option Name) (c : Cmd) : Instrument :=
  match c with
  | CSkip => deterministic skip
  | CAbort => empty
  | CSeq a b => sequence (interpret P o a) (interpret P o b)
  | CBlock a => scope (interpret P o a)
  | CDeclare d e => deterministic (classical (declare_value d e o))
  | CAssign dst e => deterministic (assignment o dst e)
  | CSample T dst e => outcomes (sample T o dst e)
  | CIf e a b => conditional o e (interpret P o a) (interpret P o b)
  | CWhile e a => fun m r => loop o e (interpret P o a) r m
  | CCall dst p es rs => call o dst p es rs (P p)
  | CQuantumDeclare d => deterministic (fresh d)
  | CQuantumInit q e => deterministic (initialize o q e)
  | CQuantumApply e q => deterministic (gate o e q)
  | CMeasure out dst e q => outcomes (measure o out dst e q)
  end.

Definition Phi (P : Environment) : Environment :=
  fun p => interpret P (owner_name p) (proc_body p).

Fixpoint approx (n : nat) : Environment :=
  match n with O => fun _ => empty | S k => Phi (approx k) end.

Definition solution : Environment := proc_body_instrument.

Theorem substitution P Q o c :
  (forall p, List.In p (calls c) -> P p = Q p) ->
  interpret P o c = interpret Q o c.
Proof.
induction c; cbn [calls interpret]; intros H; try reflexivity.
- have H1 : interpret P o c1 = interpret Q o c1.
    apply IHc1; intros p Hp; apply H, in_or_app; auto.
  have H2 : interpret P o c2 = interpret Q o c2.
    apply IHc2; intros p Hp; apply H, in_or_app; auto.
  by rewrite H1 H2.
- by rewrite (IHc H).
- have H1 : interpret P o c1 = interpret Q o c1.
    apply IHc1; intros p Hp; apply H, in_or_app; auto.
  have H2 : interpret P o c2 = interpret Q o c2.
    apply IHc2; intros p Hp; apply H, in_or_app; auto.
  by rewrite H1 H2.
- by rewrite (IHc H).
- f_equal; apply H; by left.
Qed.

Theorem solution_interpret o c : interpret solution o c = instrument o c.
Proof.
induction c; cbn [interpret]; rewrite ?IHc ?IHc1 ?IHc2;
  apply functional_extensionality_dep; intro m;
  apply functional_extensionality; intro r.
all: try (symmetry; apply instrument_while).
all: destruct r; try reflexivity.
cbn [conditional instrument instrument_at].
by destruct (typed_value bool o (build_state m 0) e) as [[|]|].
Qed.

Theorem solution_fixed : Phi solution = solution.
Proof.
apply: functional_extensionality=> p; exact: solution_interpret.
Qed.

(* Pointwise extension of partial functions.  Success keeps the complete
   dependent pair of output configuration and CP map, including zero maps. *)
Definition extends {m} (x y : Branch m) := x = None \/ x = y.

Definition instrument_le (a b : Instrument) := forall m r, extends (a m r) (b m r).

Definition env_le (P Q : Environment) := forall p, instrument_le (P p) (Q p).

Lemma follow_mono m (a b : Branch m) f g :
  extends a b -> (forall z, extends (f z) (g z)) ->
  extends (follow a f) (follow b g).
Proof.
move=> [->|->] H; first by left.
case: b=> [[z E]|]; last by left.
rewrite /follow; case: (H z)=> ->; [left|right]; reflexivity.
Qed.

Lemma loop_mono o e a b : instrument_le a b ->
  instrument_le (fun m r => loop o e a r m) (fun m r => loop o e b r m).
Proof.
move=> H m r; elim: r m=> [|i|r IH|u IHu v IHv] m; try by right.
cbn [loop]; destruct (typed_value bool o (build_state m 0) e) as [[|]|];
  cbn [bind]; try by right.
apply: follow_mono; last exact: IHv.
apply: follow_mono; first exact: H.
by move=> z; right.
Qed.

Theorem interpret_mono P Q o c : env_le P Q ->
  instrument_le (interpret P o c) (interpret Q o c).
Proof.
intros H; induction c; cbn [interpret]; try by intros m r; right.
- intros m r; destruct r; try by right.
  apply: follow_mono; [exact: IHc1|move=> z; exact: IHc2].
- intros m r; destruct r; try by right.
  apply: follow_mono; [exact: IHc|move=> z; by right].
- intros m r; destruct r; try by right.
  cbn [conditional]; destruct (typed_value bool o (build_state m 0) e) as [[|]|];
    cbn [bind]; try by right.
  + apply: follow_mono; [exact: IHc1|move=> z; by right].
  + apply: follow_mono; [exact: IHc2|move=> z; by right].
- exact: loop_mono IHc.
- intros m r; destruct r; try by right.
  cbn [call]; destruct (values_of o (build_state m 0) l) as [args|];
    cbn [bind]; last by right.
  destruct (checked_registers (meta_references m) l0) as [views|];
    cbn [bind]; last by right.
  apply: follow_mono; first by right.
  move=> z; apply: follow_mono; [exact: H|move=> u; by right].
Qed.

Theorem Phi_mono P Q : env_le P Q -> env_le (Phi P) (Phi Q).
Proof.
move=> H p; exact: interpret_mono H.
Qed.

Lemma approx_increasing n : env_le (approx n) (approx n.+1).
Proof.
elim: n=> [|n IH]; [by move=> p m r; left|exact: Phi_mono IH].
Qed.

Lemma approx_least n Q : env_le (Phi Q) Q -> env_le (approx n) Q.
Proof.
move=> H; elim: n=> [|n IH]; first by move=> p m r; left.
move=> p m r; case: (Phi_mono IH p m r)=> [E|E]; first by left.
by rewrite [approx n.+1]/= E; apply: H.
Qed.

(* The depth of a terminating path is the largest number of simultaneously
   active calls.  The second part of a sequence uses the actual intermediate
   configuration.  The rank on failed paths can be arbitrary. *)
Definition next_peak m (b : Branch m) (k : Metadata -> nat) :=
  if b is Some (existT z _) then k z else 0%N.

Fixpoint peak (r : Route) o (c : Cmd) (m : Metadata) {struct r} : nat :=
  match r, c with
  | ThenDo x y, CSeq a b =>
    maxn (peak x o a m) (next_peak (interpret solution o a m x) (peak y o b))
  | Nested x, CBlock a => peak x o a m
  | Nested x, CIf e a b =>
    match typed_value bool o (build_state m 0) e with
    | Some test => peak x o (if test then a else b) m
    | None => 0%N end
  | ThenDo x y, CWhile e a =>
    maxn (peak x o a m)
      (next_peak (follow (interpret solution o a m x) (exit m)) (peak y o c))
  | Nested x, CCall _ p es rs =>
    match values_of o (build_state m 0) es, checked_registers (meta_references m) rs with
    | Some args, Some views =>
      (next_peak (entry p args views m) (peak x (owner_name p) (proc_body p))).+1
    | _, _ => 0%N end
  | _, _ => 0%N
  end.

Definition cut {A : Type} d n (b : option A) := if (d <= n)%N then b else None.

Lemma cut_follow d n m (b : Branch m) f :
  follow (cut d n b) f = cut d n (follow b f).
Proof.
by rewrite /cut; case: leq.
Qed.

Lemma cut_next n m (b : Branch m) k f :
  follow b (fun z => cut (k z) n (f z)) = cut (next_peak b k) n (follow b f).
Proof.
case: b=> [[z E]|] //; rewrite /cut /next_peak /follow; by case: leq.
Qed.

Lemma cut_seq d n m (b : Branch m) k f :
  follow (cut d n b) (fun z => cut (k z) n (f z)) =
  cut (maxn d (next_peak b k)) n (follow b f).
Proof.
rewrite cut_follow cut_next /cut geq_max; by case: leq.
Qed.

Lemma cut_call n m (b : Branch m) p r f :
  (forall k z,
    interpret (approx k) (owner_name p) (proc_body p) z r =
    cut (peak r (owner_name p) (proc_body p) z) k
      (interpret solution (owner_name p) (proc_body p) z r)) ->
  follow b (fun z => follow (approx n p z r) f) =
  cut (next_peak b (peak r (owner_name p) (proc_body p))).+1 n
    (follow b (fun z => follow (solution p z r) f)).
Proof.
intros IH; destruct n as [|n]; first by case: b=> [[z E]|].
case: b=> [[z E]|] //.
cbn [approx Phi next_peak follow].
rewrite /Phi IH solution_interpret.
rewrite /solution /proc_body_instrument /cut ltnS.
by case: leq.
Qed.

Theorem interpret_cutoff r n o c m :
  interpret (approx n) o c m r =
  cut (peak r o c m) n (interpret solution o c m r).
Proof.
revert n o c m; induction r as [|i|x IH|x IHx y IHy];
  intros n o c m;
  destruct c as [| |a b|a|d e|dst e|T dst e|e a b|e a|dst p es rs|d|q e|e q|out dst e q];
  cbn [peak interpret sequence scope conditional loop call]; try reflexivity.
- by rewrite IH cut_follow.
- destruct (typed_value bool o (build_state m 0) e) as [[|]|];
    cbn [bind]; try reflexivity; by rewrite IH cut_follow.
- destruct (values_of o (build_state m 0) es) as [args|]; cbn [bind]; last reflexivity.
  destruct (checked_registers (meta_references m) rs) as [views|]; cbn [bind]; last reflexivity.
  apply cut_call; intros k z; apply IH.
- rewrite IHx.
  have -> : (fun z => interpret (approx n) o b z y) =
    (fun z => cut (peak y o b z) n (interpret solution o b z y)).
    apply: functional_extensionality_dep=> z; exact: IHy.
  exact: cut_seq.
- destruct (typed_value bool o (build_state m 0) e) as [[|]|]; cbn [bind].
  + rewrite IHx cut_follow.
    have H := IHy n o (CWhile e a); cbn [interpret] in H.
    have -> : loop o e (interpret (approx n) o a) y =
      (fun z => cut (peak y o (CWhile e a) z) n
        (loop o e (interpret solution o a) y z)).
      apply: functional_extensionality_dep=> z; exact: H.
    exact: cut_seq.
  + by rewrite /cut; case: leq.
  + by rewrite /cut; case: leq.
Qed.

Theorem command_stable r n o c m : (peak r o c m <= n)%N ->
  interpret (approx n) o c m r = instrument o c m r.
Proof.
by move=> H; rewrite interpret_cutoff solution_interpret /cut H.
Qed.

Theorem body_cutoff p m r n :
  approx n p m r =
  cut (peak r (owner_name p) (proc_body p) m).+1 n (solution p m r).
Proof.
destruct n as [|n]; first reflexivity.
cbn [approx]; rewrite /Phi interpret_cutoff solution_interpret.
by rewrite /cut ltnS.
Qed.

Theorem body_stable p m r n : (peak r (owner_name p) (proc_body p) m < n)%N ->
  approx n p m r = solution p m r.
Proof.
by move=> H; rewrite body_cutoff /cut H.
Qed.

Theorem solution_least Q : env_le (Phi Q) Q -> env_le solution Q.
Proof.
move=> H p m r.
pose d := (peak r (owner_name p) (proc_body p) m).+1.
have E := approx_least d H p m r.
by rewrite (@body_stable p m r d (leqnn d)) in E.
Qed.

Theorem solution_lub Q :
  env_le solution Q <-> forall n, env_le (approx n) Q.
Proof.
split.
- move=> H n p m r; rewrite body_cutoff /cut; case: leq.
  + exact: H.
  + by left.
- move=> H p m r.
  pose d := (peak r (owner_name p) (proc_body p) m).+1.
  have E := H d p m r.
  by rewrite (@body_stable p m r d (leqnn d)) in E.
Qed.

(* Wrap an arbitrary body environment in the same entry and return maps as
   a top-level invocation.  The first activation counts as depth one. *)
Definition invoke (P : Environment) p args views input r : ReturnBranch input :=
  follow_return (entry p args views input)
    (fun begin => follow_return (P p begin r) (finish_proc p input)).

Definition procedure_peak p args views input r :=
  (next_peak (entry p args views input) (peak r (owner_name p) (proc_body p))).+1.

Theorem invoke_cutoff n p args views input r :
  invoke (approx n) p args views input r =
  cut (procedure_peak p args views input r) n
    (procedure_instrument p args views input r).
Proof.
rewrite /invoke /procedure_instrument /procedure_peak.
case: (entry p args views input)=> [[z E]|].
- cbn [follow_return next_peak]; rewrite body_cutoff /solution /cut.
  by case: leq.
- by rewrite /cut; case: leq.
Qed.

Theorem command_action n o c input r rho :
  apply_branch rho (interpret (approx n) o c input r) =
  cut (peak r o c input) n (eval_route r o c (build_state input rho)).
Proof.
rewrite interpret_cutoff solution_interpret -instrument_action /cut.
by case: leq.
Qed.

Theorem invocation_action n p args views input r rho :
  apply_return rho (invoke (approx n) p args views input r) =
  cut (procedure_peak p args views input r) n (run_proc r p args views (build_state input rho)).
Proof.
by rewrite invoke_cutoff -procedure_action /cut; case: leq.
Qed.

Definition command_kernel n o c input output :=
  aggregate_channel (interpret (approx n) o c input) output.

Definition procedure_kernel n p args views input output value :
  'SO(Space input, Space output) :=
  sum (fun r => if invoke (approx n) p args views input r is Some b
    then result_at output value b else 0).

Definition return_event n p args views input event : 'SO(Space input) :=
  sum (fun r => if invoke (approx n) p args views input r is Some b
    then event_branch event b else 0).

Theorem command_kernelE n o c input output :
  command_kernel n o c input output =
  CQLimits.bounded (fun r => peak r o c input)
    (fun r => if instrument o c input r is Some op then channel_at output op else 0) n.
Proof.
rewrite /command_kernel /aggregate_channel /CQLimits.bounded.
apply: cqstate.eq_sum=> r; rewrite interpret_cutoff solution_interpret /CQLimits.filtered /cut.
by case: leq.
Qed.

Theorem procedure_kernelE n p args views input output value :
  procedure_kernel n p args views input output value =
  CQLimits.bounded (procedure_peak p args views input)
    (fun r => if procedure_instrument p args views input r is Some b
      then result_at output value b else 0) n.
Proof.
rewrite /procedure_kernel /CQLimits.bounded.
apply: cqstate.eq_sum=> r; rewrite invoke_cutoff /CQLimits.filtered /cut.
by case: leq.
Qed.

Theorem return_eventE n p args views input event :
  return_event n p args views input event =
  CQLimits.bounded (procedure_peak p args views input)
    (fun r => if procedure_instrument p args views input r is Some b
      then event_branch event b else 0) n.
Proof.
rewrite /return_event /CQLimits.bounded.
apply: cqstate.eq_sum=> r; rewrite invoke_cutoff /CQLimits.filtered /cut.
by case: leq.
Qed.

Lemma procedure_zero p args views input output value :
  procedure_kernel 0 p args views input output value = 0.
Proof.
rewrite procedure_kernelE /CQLimits.bounded /CQLimits.filtered /procedure_peak.
exact: summable_sum_cst0.
Qed.

Lemma event_zero p args views input event :
  return_event 0 p args views input event = 0.
Proof.
rewrite return_eventE /CQLimits.bounded /CQLimits.filtered /procedure_peak.
exact: summable_sum_cst0.
Qed.

(* Each block has a norm limit and a least upper bound for the CP order. *)
Section Limits.
Variables U V : chsType.

Record IncreasingLimit (K : nat -> 'SO(U, V)) (L : 'SO(U, V)) : Prop := {
  stage_cp : forall n, K n \is cpmap;
  stage_mono : forall n m, (n <= m)%N -> K n ⊑ K m;
  stage_upper : forall n, K n ⊑ L;
  stage_cvg : (K @ \oo --> L)%classic;
  stage_limit : lim (K @ \oo)%classic = L;
  stage_lub : forall B, L ⊑ B <-> forall n, K n ⊑ B
}.

Lemma series_limit (rank : Route -> nat) (f : Route -> 'SO(U, V)) :
  summable f -> (forall r, f r \is cpmap) ->
  IncreasingLimit (CQLimits.bounded rank f) (sum f).
Proof.
move=> S C.
have upper n := CQWhile.bounded_upper rank n S C.
have cvg := CQLimits.bounded_rank_cvg rank S.
have limE := CQLimits.bounded_rank_lim rank S.
constructor.
- move=> n; exact: CQWhile.bounded_cp S C.
- move=> n m H; exact: CQWhile.bounded_mono S C H.
- exact: upper.
- exact: cvg.
- exact: limE.
- move=> B; split.
  + move=> H n; exact: (le_trans (upper n) H).
  + move=> H; rewrite -limE; apply: lim_lev; last exact: H.
    apply/cvg_ex; exists (sum f); exact: cvg.
Qed.
End Limits.

Theorem command_limit o c input output :
  IncreasingLimit (fun n => command_kernel n o c input output)
    (denote o c input output).
Proof.
have -> : (fun n => command_kernel n o c input output) =
  CQLimits.bounded (fun r => peak r o c input)
    (fun r => if instrument o c input r is Some op then channel_at output op else 0).
  apply: funext=> n; exact: command_kernelE.
apply: series_limit; first exact: instrument_summable.
move=> r; case: (instrument o c input r)=> [op|].
- exact: CQAggregation.channel_at_cp.
- exact: is_cpmap.
Qed.

Theorem procedure_limit p args views input output value :
  IncreasingLimit (fun n => procedure_kernel n p args views input output value)
    (denote_proc p args views input output value).
Proof.
have -> : (fun n => procedure_kernel n p args views input output value) =
  CQLimits.bounded (procedure_peak p args views input)
    (fun r => if procedure_instrument p args views input r is Some b
      then result_at output value b else 0).
  apply: funext=> n; exact: procedure_kernelE.
apply: series_limit; first exact: procedure_summable.
move=> r; case: (procedure_instrument p args views input r)=> [b|].
- exact: result_at_cp.
- exact: is_cpmap.
Qed.

Theorem event_limit p args views input event :
  IncreasingLimit (fun n => return_event n p args views input event)
    (event_kernel p args views input event).
Proof.
have -> : (fun n => return_event n p args views input event) =
  CQLimits.bounded (procedure_peak p args views input)
    (fun r => if procedure_instrument p args views input r is Some b
      then event_branch event b else 0).
  apply: funext=> n; exact: return_eventE.
apply: series_limit; first exact: event_summable.
move=> r; case: (procedure_instrument p args views input r)=> [b|].
- exact: event_branch_cp.
- exact: is_cpmap.
Qed.

Section Loop.
Variables (o : option Name) (e : Expr) (body : Cmd) (input output : Metadata).

Local Notation W := (CWhile e body).

Definition joint n l :=
  aggregate_channel (fun r => loop_iter l o e (interpret (approx n) o body) input r) output.

Let rank r := peak r o W input.
Let term r := if instrument o W input r is Some op then channel_at output op else 0.

Lemma jointE n l :
  joint n l = CQLimits.bounded CQWhile.depth
    (CQLimits.filtered (fun r => (rank r <= n)%N) term) l.
Proof.
rewrite /joint /aggregate_channel /CQLimits.bounded.
apply: cqstate.eq_sum=> r.
have H := interpret_cutoff r n o W input.
rewrite solution_interpret in H; cbn [interpret] in H.
rewrite CQWhile.loop_cutoff H /CQLimits.filtered /rank /term /cut.
by case: leq; case: leq.
Qed.

Lemma jointE' n l :
  joint n l = CQLimits.bounded rank
    (CQLimits.filtered (fun r => (CQWhile.depth r <= l)%N) term) n.
Proof.
rewrite jointE /CQLimits.bounded.
apply: cqstate.eq_sum=> r; rewrite /CQLimits.filtered.
by case: leq; case: leq.
Qed.

Lemma filtered_limit (depth : Route -> nat) (ok : Route -> bool) :
  IncreasingLimit (CQLimits.bounded depth (CQLimits.filtered ok term))
    (sum (CQLimits.filtered ok term)).
Proof.
apply: series_limit.
- apply: CQLimits.filtered_summable; exact: instrument_summable.
- move=> r; rewrite /CQLimits.filtered; case: (ok r).
  + exact: CQWhile.loop_term_cp.
  + exact: is_cpmap.
Qed.

Theorem guard_limit n :
  IncreasingLimit (joint n) (command_kernel n o W input output).
Proof.
rewrite command_kernelE.
have -> : joint n = CQLimits.bounded CQWhile.depth
  (CQLimits.filtered (fun r => (rank r <= n)%N) term).
  apply: funext=> l; exact: jointE.
exact: filtered_limit.
Qed.

Theorem call_limit l :
  IncreasingLimit (fun n => joint n l) (CQWhile.approximant l o e body input output).
Proof.
rewrite CQWhile.approximantE.
have -> : (fun n => joint n l) = CQLimits.bounded rank
  (CQLimits.filtered (fun r => (CQWhile.depth r <= l)%N) term).
  apply: funext=> n; exact: jointE'.
exact: filtered_limit.
Qed.

Theorem guards_then_calls B :
  denote o W input output ⊑ B <-> forall n l, joint n l ⊑ B.
Proof.
pose proof (stage_lub (command_limit o W input output) B) as H.
split.
- intros K n.
  exact (proj1 (stage_lub (guard_limit n) B) (proj1 H K n)).
- intros K.
  exact (proj2 H (fun n => proj2 (stage_lub (guard_limit n) B) (K n))).
Qed.

Theorem calls_then_guards B :
  denote o W input output ⊑ B <-> forall l n, joint n l ⊑ B.
Proof.
split.
- intros K l n.
  exact (proj1 (guards_then_calls B) K n l).
- intros K.
  exact (proj2 (guards_then_calls B) (fun n l => K l n)).
Qed.

Theorem iterated_limits :
  lim ((fun n => lim (joint n @ \oo)%classic) @ \oo)%classic = denote o W input output /\
  lim ((fun l => lim ((fun n => joint n l) @ \oo)%classic) @ \oo)%classic =
    denote o W input output.
Proof.
split.
- have -> : (fun n => lim (joint n @ \oo)%classic) =
    (fun n => command_kernel n o W input output).
    apply: funext=> n; exact: (stage_limit (guard_limit n)).
  exact: (stage_limit (command_limit o W input output)).
- have -> : (fun l => lim ((fun n => joint n l) @ \oo)%classic) =
    (fun l => CQWhile.approximant l o e body input output).
    apply: funext=> l; exact: (stage_limit (call_limit l)).
  exact: CQWhile.while_limit.
Qed.

End Loop.
End CQRecursion.

Module EventLaws.
Import CQState CQProcedures CQRecursion.

Theorem event_cptn p args views input event :
  event_kernel p args views input event \is cptn.
Proof.
apply/(cp_isqoP (CPMap_Build (event_kernel_cp p args views input event)))=> rho P.
rewrite -event_probability.
have B := (@procedure_event_mass CQMass.countable_mass_laws
  PhysicalInstance.subsystem_laws p args views (build_state input rho) event P).2.
exact: (andP B).2.
Qed.

(* A bounded complex reward has absolutely summable route contributions.
   Only routes are enumerated. The set of possible results can be arbitrary. *)
Theorem expectation_summable p args views s (reward : Value -> hermitian.C) (B : hermitian.C) :
  admissible s -> (forall v, `|reward v| <= B) ->
  summable (fun r => if run_proc r p args views s is Some result
    then mass result.1 * reward result.2 else 0).
Proof.
move=> A R.
have [_ F] := @procedure_routes_safe p args views s A.
have B0 : 0 <= B := le_trans (normr_ge0 _) (R (Box tt)).
have bound := @CQMass.fits_scale _ _ _ _ B0 F.
apply: psum_ubounded_summable; exists (mass s * B)=> J.
apply: (le_trans _ (bound.2 J)); rewrite /psum /normf.
apply: ler_sum=> r _.
have N := F.1 (val r).
case: (run_proc (val r) p args views s) N=> [[t v]|] /= N.
- rewrite normrM ger0_norm //.
  by apply: ler_wpM2l.
- by rewrite normr0 mul0r.
Qed.

(* Reindex each completed route by the unique event that contains its
   result. Routes outside the union have zero contribution. *)
Section CountableUnion.
Variables (p : Proc) (args : list Value) (views : list View) (s : State).
Variable E : nat -> Value -> bool.

Definition union_event (v : Value) :=
  if excluded_middle_informative (exists i, E i v) then true else false.

Definition index (v : Value) := epsilon (inhabits 0%N) (fun i => E i v = true).

Lemma select v : E (index v) v = union_event v.
Proof.
rewrite /union_event; case: excluded_middle_informative=> [H|H].
- exact: epsilon_spec H.
- case Q: (E _ _)=> //; exfalso; apply H.
  now exists (index v).
Qed.

Definition label r :=
  if run_proc r p args views s is Some result then index result.2 else 0%N.

Definition mark (r : Route) := (label r, r).

Definition unmark (ir : nat * Route) :=
  if ir.1 == label ir.2 then Some ir.2 else None.

Lemma markK : pcancel mark unmark.
Proof.
by move=> r; rewrite /mark /unmark /= eqxx.
Qed.

Lemma unmarkK : ocancel unmark mark.
Proof.
move=> [i r]; rewrite /unmark /=.
case: eqP=> [->|_] //.
Qed.

Definition contribution (ir : nat * Route) :=
  if run_proc ir.2 p args views s is Some result then
    if E ir.1 result.2 then mass result.1 else 0
  else 0.

Lemma marked_contribution :
  (contribution \o mark)%FUN =
  (fun r => if run_proc r p args views s is Some result then
    if union_event result.2 then mass result.1 else 0
    else 0).
Proof.
apply: funext=> r.
rewrite /contribution /mark /label /=.
case: run_proc=> [[t v]|] //=.
by rewrite select.
Qed.

Hypothesis disjoint : forall i j v, E i v -> E j v -> i = j.

Lemma unmarked_zero : cqstate.Hf unmark contribution.
Proof.
move=> [i r]; rewrite /unmark /contribution /= /label.
case: run_proc=> [[t v]|] //=.
case: eqP=> [|N]; first by discriminate.
move=> _.
case H: (E i v)=> //.
exfalso.
apply N.
apply (@disjoint i (index v) v H).
rewrite select /union_event.
case: excluded_middle_informative=> // C.
exfalso.
apply C.
now exists i.
Qed.

Theorem countable_additivity : admissible s ->
  summable (fun i => procedure_probability p args views s (E i)) /\
  procedure_probability p args views s union_event =
    sum (fun i => procedure_probability p args views s (E i)).
Proof.
move=> P.
have S : summable (contribution \o mark)%FUN.
  rewrite marked_contribution.
  exact: (@procedure_event_mass CQMass.countable_mass_laws
    PhysicalInstance.subsystem_laws p args views s union_event P).1.
have T : summable contribution :=
  (proj1 (cqstate.reindex_summableP_simple markK unmarkK Atomic unmarked_zero)) S.
split; first exact: (coupling.summable_curry T).2.
rewrite -(coupling.sum_curry T).
rewrite (cqstate.sum_reindex_simple markK unmarkK Atomic unmarked_zero S).
by rewrite marked_contribution.
Qed.

End CountableUnion.

Section Returning.
Variables (p : Proc) (args : list Value) (views : list View).
Variables (input : Metadata) (rho : Density (meta_layout input)) (event : Value -> bool).

Definition approximation n := \Tr (return_event n p args views input event rho).

Lemma increasing : rho \is psdlf ->
  forall n m, (n <= m)%N -> approximation n <= approximation m.
Proof.
move=> P n m nm.
have T := stage_mono (event_limit p args views input event) nm.
rewrite lesoE in T.
have H := cp_psdP (CPMap_Build T) P.
change (is_true ((return_event m p args views input event -
  return_event n p args views input event) rho \is psdlf)) in H.
rewrite add_soE opp_soE in H.
apply: lef_trlf.
rewrite lefE.
exact H.
Qed.

Theorem return_cvg :
  (approximation @ \oo --> procedure_probability p args views
    (build_state input rho) event)%classic.
Proof.
rewrite event_probability.
have L : linear (fun E : 'SO(Space input) => \Tr (E rho)).
  by move=> a E F; rewrite !soE linearP.
have H := event_limit p args views input event.
have C : cvg ((fun n => return_event n p args views input event) @ \oo)%classic.
  apply/cvg_ex; exists (event_kernel p args views input event).
  exact: stage_cvg H.
have A := linear_is_cvgP L C.
rewrite (linear_limP L C) (stage_limit H) in A.
exact: A.
Qed.

End Returning.
End EventLaws.

Module CQKernels.
Import CQState CQProcedures CQAggregation CQDenotation CQComposition.

(**md
## Command and procedure kernels

The types of native values and configuration indices can be larger than a
MathComp choiceType. First bound the trace on every duplicate-free finite
list in these original types. Every injectively indexed family of outputs
then gives a kernel. For each fixed input, representative routes supply an
index containing every nonzero block. Composition through this index gives
the denotation of sequential composition.
*)
(* For the trace bound only, pair an output with its return value.
   The extra head is an injective representation in Metadata. *)
Definition tag (m : Metadata) (v : Value) :=
  Meta (meta_globals m) ((EmptyString, Some v) :: meta_locals m)
    (meta_references m) (meta_layout m) (meta_fresh m).

Definition tagged (b : Metadata * Value) := tag (fst b) (snd b).

Definition tag_state (s : State) (v : Value) :=
  MkState (globals s) ((EmptyString, Some v) :: locals s)
    (references s) (heap s) (fresh_id s).

Lemma tagged_inj : injective tagged.
Proof.
move=> [[g l e L j] v] [[h n d R k] w] /=.
rewrite /tagged /tag /=.
by move=> [-> -> -> -> -> ->].
Qed.

Lemma tag_at m v s w :
  state_at (tag m v) (tag_state s w) = result_state_at m v (s, w).
Proof.
rewrite /result_state_at /=; case: excluded_middle_informative=> [H|N] /=; first subst w.
- case: (excluded_middle_informative (reify_state s = m))=> [H|N]; first subst m.
  + case: s=> g l e [L rho] j.
    exact: (etrans (@state_at_build (tag (Meta g l e L j) v) rho)
      (esym (@state_at_build (Meta g l e L j) rho))).
  + rewrite (state_at_other N).
    apply: state_at_other=> E.
    have Q := @tagged_inj (reify_state s, v) (m, v) E.
    by apply: N; case: Q.
- apply: state_at_other=> E.
  have Q := @tagged_inj (reify_state s, w) (m, v) E.
  by apply: N; case: Q.
Qed.

Definition with_value (b : State * Value) := tag_state (fst b) (snd b).

Lemma tagged_safe p args views s : admissible s ->
  safe_family (mass s) (fun r => option_map with_value (run_proc r p args views s)).
Proof.
move=> P.
have [A B] := procedure_routes_safe p args views s P.
split.
- move=> r t.
  case E: run_proc=> [[u v]|] //= [ <-].
  exact: A r u (congr1 (option_map fst) E).
- have -> : (fun r => result_mass (option_map with_value (run_proc r p args views s))) =
    (fun r => result_mass (option_map fst (run_proc r p args views s))).
  by apply: funext=> r; case: (run_proc r p args views s)=> [[u v]|].
  exact B.
Qed.

Lemma distinct_map (A B : Type) (f : A -> B) xs :
  injective f -> NoDup xs -> NoDup (List.map f xs).
Proof.
move=> inj ND.
induction ND as [|x xs N D IH]; constructor=> // inside.
move: (proj1 (List.in_map_iff _ _ _) inside)=> [y [/inj E H]].
by apply: N; rewrite -E.
Qed.

Definition return_mass (d : forall m, Value -> 'End(Space m)) (xs : list (Metadata * Value)) :=
  List.fold_right (fun b rest => \Tr (d (fst b) (snd b)) + rest) 0 xs.

Theorem procedure_mass p args views input rho xs :
  rho \is psdlf -> NoDup xs ->
  return_mass (fun m v => denote_proc p args views input m v rho) xs <= \Tr rho.
Proof.
move=> P D.
pose run r := option_map with_value (run_proc r p args views (build_state input rho)).
have S : safe_family (\Tr rho) run := @tagged_safe p args views (build_state input rho) P.
have Q : return_mass (fun m v => denote_proc p args views input m v rho) xs =
  finite_mass (aggregate_state run) (List.map tagged xs).
  clear D.
  elim: xs=> [|[m v] xs IH] //=.
  rewrite /return_mass /finite_mass /= in IH *.
  rewrite IH; congr (_ + _); congr (\Tr _).
  rewrite -procedure_operational_denotational /operational_proc /aggregate_state.
  apply: cqstate.eq_sum=> r; rewrite /run.
  case: run_proc=> [[s w]|] //=.
  symmetry.
  exact: tag_at.
rewrite Q.
exact: aggregate_mass_bound S (distinct_map tagged_inj D).
Qed.

Lemma enum_nodup (I : finType) : NoDup (enum I).
Proof.
have Q : uniq (enum I) := enum_uniq _.
move: Q.
generalize (enum I)=> xs.
elim: xs=> [|x xs IH]; first constructor.
move=> /= /andP [N D].
constructor; last exact: IH D.
move=> H.
move/negP: N=> N.
apply: N.
clear IH D.
induction xs as [|y xs IH]; first contradiction.
rewrite seq.in_cons.
apply/orP; case: H=> [->|H]; [by left|right; exact: IH H].
Qed.

Section Indexed.
Variables (X Y : choiceType).
Variable inputs : X -> Metadata.
Variable outputs : Y -> Metadata.
Variable results : Y -> Metadata * Value.

Definition source := @Kernels.Idx X (fun x => Space (inputs x)).

Definition target := @Kernels.Idx Y (fun y => Space (outputs y)).

Definition returns := @Kernels.Idx Y (fun y => Space (fst (results y))).

Lemma enumerated (A : Type) (f : Y -> A) (a : {fset Y}) : injective f ->
  NoDup (List.map (fun y : a => f (val y)) (enum {: a})).
Proof.
move=> F.
apply: distinct_map; last exact: enum_nodup.
move=> y z H.
exact: val_inj (F _ _ H).
Qed.

Lemma command_contract o c x rho : injective outputs -> rho \is psdlf ->
  Kernels.trace_bound (fun y => \Tr (denote o c (inputs x) (outputs y) rho)) (\Tr rho).
Proof.
move=> F P a.
rewrite /psum -big_enum.
have B := @kernel_mass o c (inputs x) rho _ P (enumerated a F).
apply: (le_trans _ B); rewrite le_eqVlt.
apply/orP; left; apply/eqP.
rewrite /finite_mass.
by elim: (enum {: a})=> [|y ys IH]; rewrite ?big_nil ?big_cons /= ?IH.
Qed.

Lemma procedure_contract p args views x rho : injective results -> rho \is psdlf ->
  Kernels.trace_bound (fun y =>
    \Tr (denote_proc p args views (inputs x) (fst (results y)) (snd (results y)) rho))
    (\Tr rho).
Proof.
move=> F P a.
rewrite /psum -big_enum.
have B := @procedure_mass p args views (inputs x) rho _ P (enumerated a F).
apply: (le_trans _ B); rewrite le_eqVlt.
apply/orP; left; apply/eqP.
rewrite /return_mass.
by elim: (enum {: a})=> [|y ys IH]; rewrite ?big_nil ?big_cons /= ?IH.
Qed.

Definition command o c (D : injective outputs) : Kernels.Kernel source target :=
  @Kernels.Pack source target (fun x y => denote o c (inputs x) (outputs y))
    (fun x y => denotation_cp o c (inputs x) (outputs y))
    (fun x rho => @command_contract o c x rho D).

Definition procedure p args views (D : injective results) : Kernels.Kernel source returns :=
  @Kernels.Pack source returns (fun x y =>
    denote_proc p args views (inputs x) (fst (results y)) (snd (results y)))
    (fun x y => procedure_denotation_cp p args views (inputs x)
      (fst (results y)) (snd (results y)))
    (fun x rho => @procedure_contract p args views x rho D).

End Indexed.

(* One representative route for each possible output, independently
   of the cardinality of the carrier of classical values. *)
Section Representatives.
Variables (A : Type) (labels : Route -> option A).

Definition choose a := epsilon (inhabits Atomic) (fun r => labels r = Some a).

Definition keep r := if labels r is Some a then choose a == r else false.

Definition row := {r : Route | keep r}.

Definition key (i : row) : A.
Proof.
case: i=> r.
rewrite /keep.
case: (labels r)=> [a|] // _.
Defined.

Lemma key_valid (i : row) : labels (val i) = Some (key i).
Proof.
case: i=> r D.
rewrite /key /=.
move: D.
rewrite /keep.
by case: (labels r).
Qed.

Lemma choose_key (i : row) : choose (key i) = val i.
Proof.
have D := valP i.
rewrite /keep (key_valid i) in D.
exact: eqP D.
Qed.

Lemma key_inj : injective key.
Proof.
move=> i j E.
apply: val_inj.
by rewrite -!choose_key E.
Qed.

Lemma key_complete a : (exists r, labels r = Some a) -> exists i, key i = a.
Proof.
move=> H.
have E : labels (choose a) = Some a := epsilon_spec _ _ H.
have D : keep (choose a) by rewrite /keep E eqxx.
exists (exist _ (choose a) D).
move: (key_valid (exist _ (choose a) D)).
change (labels (choose a) = Some (key (exist _ (choose a) D)) ->
  key (exist _ (choose a) D) = a).
by rewrite E; case.
Qed.

End Representatives.

Definition command_labels o c input r :=
  CQComposition.target (instrument o c input r).

Definition procedure_labels p args views input r :=
  match procedure_instrument p args views input r with
  | Some (existT m _, v) => Some (m, v)
  | None => None
  end.

Lemma command_complete o c input output :
  denote o c input output <> 0 ->
  exists i : row (command_labels o c input), key i = output.
Proof.
move=> N.
apply: key_complete.
apply: NNPP=> absent.
apply: N.
rewrite /denote /aggregate_channel.
transitivity (sum (fun _ : Route => (0 : 'SO(Space input, Space output))));
  last exact: summable_sum_cst0.
apply: cqstate.eq_sum=> r.
case E: (instrument o c input r)=> [[m F]|] //=.
apply: CQComposition.channel_at_different=> equal.
apply: absent.
exists r.
by rewrite /command_labels E /CQComposition.target equal.
Qed.

Lemma procedure_complete p args views input output v :
  denote_proc p args views input output v <> 0 ->
  exists i : row (procedure_labels p args views input), key i = (output, v).
Proof.
move=> N.
apply: key_complete.
apply: NNPP=> absent.
apply: N.
rewrite /denote_proc.
transitivity (sum (fun _ : Route => (0 : 'SO(Space input, Space output))));
  last exact: summable_sum_cst0.
apply: cqstate.eq_sum=> r.
case E: (procedure_instrument p args views input r)=> [[[m F] w]|] //=.
rewrite /result_at /=.
case: excluded_middle_informative=> [H|_] //.
apply: CQComposition.channel_at_different=> equal.
apply: absent.
exists r.
by rewrite /procedure_labels E H equal.
Qed.

Definition command_row o c input :=
  command (fun _ : unit => input) o c (@key_inj _ (command_labels o c input)).

Definition procedure_row p args views input :=
  procedure (fun _ : unit => input) p args views
    (@key_inj _ (procedure_labels p args views input)).

Theorem command_rowE o c input i :
  command_row o c input tt i = denote o c input (key i).
Proof.
reflexivity.
Qed.

Theorem procedure_rowE p args views input i :
  procedure_row p args views input tt i =
  denote_proc p args views input (fst (key i)) (snd (key i)).
Proof.
reflexivity.
Qed.

(* Composition is exact if the intermediate index includes the
   targets of every successful branch of the first command. *)
Section Composition.
Variables (X Y Z : choiceType) (xs : X -> Metadata) (ys : Y -> Metadata)
  (zs : Z -> Metadata).

Variables (D : injective ys) (F : injective zs).
Variables (o : option Name) (a b : Cmd).
Hypothesis complete : forall x r m,
  command_labels o a (xs x) r = Some m -> exists y, ys y = m.

Lemma regroup_term x z (base : Y) :
  after_first (instrument o a (xs x)) (denote o b) (zs z) =
  sum (fun y => denote o b (ys y) (zs z) :o denote o a (xs x) (ys y)).
Proof.
pose f r := epsilon (inhabits base)
  (fun y => command_labels o a (xs x) r = Some (ys y)).
have M r m (H : command_labels o a (xs x) r = Some m) : ys (f r) = m.
  have [y E] := complete H.
  have Q : command_labels o a (xs x) r = Some (ys (f r)).
    rewrite /f.
    apply epsilon_spec.
    exists y.
    by rewrite E.
  by move: Q; rewrite H; case.
have S : summable (fun r => post (zs z) (denote o b) (instrument o a (xs x) r)).
  apply: post_summable; last by move=> m; exact: instrument_summable.
  apply: sequence_pair_summable.
  have H := instrument_summable o (CSeq a b) (xs x) (zs z).
  by rewrite instrument_sequence in H.
rewrite /after_first -(cqstate.sdlet_sum f (Summable.build S)).
apply: cqstate.eq_sum=> y; rewrite /cqstate.sdlet_def.
rewrite /denote /aggregate_channel -sum_precompose; first exact: instrument_summable.
apply: cqstate.eq_sum=> r; rewrite /cqstate.sunit_def.
case E: (instrument o a (xs x) r)=> [[m G]|].
- have H : ys (f r) = m.
    apply: M.
    by rewrite /command_labels E.
  subst m.
  case: eqP=> [L|L].
  + subst y.
    by rewrite channel_at_self /= E.
  + have N : ys (f r) <> ys y by move=> /D H; apply: L; symmetry.
    by rewrite (channel_at_different G N) comp_so0r.
- by case: eqP=> _; rewrite /= ?E /post comp_so0r.
Qed.

Theorem command_composition x z :
  command xs o (CSeq a b) F x z =
  Kernels.compose (command xs o a D) (command ys o b F) x z.
Proof.
change (denote o (CSeq a b) (xs x) (zs z) =
  sum (fun y => denote o b (ys y) (zs z) :o denote o a (xs x) (ys y))).
rewrite CQComposition.sequence_kernel.
case: (classic (inhabited Y))=> [[base]|empty]; first exact: regroup_term base.
rewrite /after_first.
transitivity (0 : 'SO(Space (xs x), Space (zs z))).
- transitivity (sum (fun _ : Route => (0 : 'SO(Space (xs x), Space (zs z)))));
    last exact: summable_sum_cst0.
  apply: cqstate.eq_sum=> r.
  case E: (instrument o a (xs x) r)=> [[m G]|] //.
  have H : command_labels o a (xs x) r = Some m by rewrite /command_labels E.
  have [y _] := complete H.
  exfalso.
  exact: empty (inhabits y).
- symmetry.
  transitivity (sum (fun _ : Y => (0 : 'SO(Space (xs x), Space (zs z)))));
    last exact: summable_sum_cst0.
  apply: cqstate.eq_sum=> y.
  exfalso.
  exact: empty (inhabits y).
Qed.

End Composition.

Theorem sequence o a b input (Z : choiceType) (zs : Z -> Metadata) (F : injective zs) z :
  denote o (CSeq a b) input (zs z) =
  Kernels.compose (command_row o a input)
    (command (@key _ (command_labels o a input)) o b F) tt z.
Proof.
apply: command_composition=> x r m H.
apply: key_complete.
by exists r.
Qed.

End CQKernels.

(* Equations (3) to (6) on the argument, caller and return spaces.
   A call consults the procedure environment once. The postoperation
   for a scope is indexed by the input that opened it. *)
Module KernelSemantics.
Import Kernels.

Section Interpretation.
Variable S : Index.
Variables (A B : Proc -> Index).
Variable primitive : option Name -> Cmd -> Kernel S S.
Variable test : option Name -> Expr -> S -> option bool.
Variable close : S -> Partial S S.
Variable arguments : option Name -> forall p, list Expr -> list QReg -> Partial S (A p).
Variable write : option Name -> Pattern -> forall p, Partial (B p) S.
Variable enter : forall p, Partial (A p) S.
Variable leave : forall p, A p -> Partial S (B p).

Definition scope (K : Kernel S S) :=
  select (fun x => compose K (partial (close x))).

Fixpoint denote (P : Family A B) (o : option Name) (c : Cmd) : Kernel S S :=
  match c with
  | CSkip => identity S
  | CAbort => zero S S
  | CSeq a b => compose (denote P o a) (denote P o b)
  | CBlock a => scope (denote P o a)
  | CIf e a b => branch (test o e) (scope (denote P o a)) (scope (denote P o b))
  | CWhile e a => loop (test o e) (scope (denote P o a))
  | CCall d p es rs =>
    compose (partial (arguments o p es rs)) (compose (P p) (partial (@write o d p)))
  | _ => primitive o c
  end.

Definition Phi (P : Family A B) : Family A B :=
  fun p => select (fun x =>
    compose (partial (@enter p))
      (compose (denote P (owner_name p) (proc_body p)) (partial (@leave p x)))).

Lemma scope_continuous (F : Family A B -> Kernel S S) :
  Continuous F -> Continuous (fun P => scope (F P)).
Proof.
move=> H; apply: continuous_select=> x.
apply: continuous_comp; [exact H |exact: constant].
Qed.

Theorem command_continuous o c : Continuous (fun P => denote P o c).
Proof.
induction c; cbn [denote]; try exact: constant.
- exact: continuous_comp IHc1 IHc2.
- exact: scope_continuous IHc.
- apply: continuous_branch; apply: scope_continuous; assumption.
- apply: continuous_loop.
  exact: scope_continuous IHc.
- apply: continuous_comp; first exact: constant.
  apply: continuous_comp; [exact: component |exact: constant].
Qed.

Theorem Phi_continuous p : Continuous (fun P => Phi P p).
Proof.
apply: continuous_select=> x; apply: continuous_comp; first exact: constant.
apply: continuous_comp; [exact: command_continuous |exact: constant].
Qed.

Definition meaning := solution Phi_continuous.

Theorem fixed_point : meaning = Phi meaning.
Proof.
exact: fixed.
Qed.

Theorem least_fixed_point Q : refines (Phi Q) Q -> refines meaning Q.
Proof.
exact: least_solution.
Qed.

Theorem expansion o c :
  denote meaning o c = sup (mapped (mono (command_continuous o c))
    (iterate_chain Phi_continuous)).
Proof.
by rewrite preserves_join.
Qed.

Theorem substitution P Q o c :
  (forall p, List.In p (calls c) -> P p = Q p) ->
  denote P o c = denote Q o c.
Proof.
induction c; cbn [calls denote]; intros H; try reflexivity.
- have H1 : denote P o c1 = denote Q o c1.
    apply IHc1; intros p Hp; apply H, in_or_app; auto.
  have H2 : denote P o c2 = denote Q o c2.
    apply IHc2; intros p Hp; apply H, in_or_app; auto.
  by rewrite H1 H2.
- by rewrite (IHc H).
- have H1 : denote P o c1 = denote Q o c1.
    apply IHc1; intros p Hp; apply H, in_or_app; auto.
  have H2 : denote P o c2 = denote Q o c2.
    apply IHc2; intros p Hp; apply H, in_or_app; auto.
  by rewrite H1 H2.
- by rewrite (IHc H).
- by rewrite (H _ (or_introl erefl)).
Qed.

Theorem scoped_expansion o e c :
  denote meaning o (CWhile e c) =
  let H := mapped (mono (scope_continuous (command_continuous o c)))
    (iterate_chain Phi_continuous) in
  sup (inner_chain (test o e) H).
Proof.
cbv zeta.
rewrite -interchange loop_sup (preserves_join (scope_continuous (command_continuous o c))
  (iterate_chain Phi_continuous)).
by [].
Qed.

Definition module_component M p (_ : Own M p) := meaning p.

(* The relation excludes illegal arguments and describes preservation
   of the caller's frame, layout and private storage. *)
Variable allowed : forall p, A p -> B p -> Prop.

Definition admissible (P : Family A B) :=
  forall p x y, ~ @allowed p x y -> P p x y = 0.

Lemma admissible_limit f (H : chain f) :
  (forall n, admissible (f n)) -> admissible (join H).
Proof.
move=> G p x y N; rewrite /join /=.
have E : (fun n => f n p x y) = (fun _ : nat => 0).
  apply: functional_extensionality=> n; exact: G n p x y N.
by rewrite E lim_cst.
Qed.

Theorem admissible_solution :
  (forall P, admissible P -> admissible (Phi P)) -> admissible meaning.
Proof.
move=> G; apply: admissible_limit=> n.
elim: n=> [|n H]; first by move=> p x y N.
exact: G _ H.
Qed.

End Interpretation.
End KernelSemantics.

Module TypedSemantics.
Import ContextExecution ContextPreservation.

Unset Implicit Arguments.
Local Open Scope list_scope.

Record ContextAt := Gamma {
  kind : ProcKind;
  owner : Origin;
  classical : Context;
  quantum : QContext
}.

Definition visibleC G := classical G ++ origin_fieldsC (owner G).

Definition visibleQ G := quantum G ++ origin_fieldsQ (owner G).

(* All origins and callees must agree on the schema for a common name,
   including across two otherwise independent call graphs. *)
Definition component (G : ContextAt) (c : Cmd) (n : Node) :=
  (exists M, owner G = Some M /\ Reach (ModuleNode M) n) \/
  exists p, In p (calls c) /\ Reach (ProcNode p) n.

Record WellFormed (G : ContextAt) (c : Cmd) : Prop := {
  distinct : NoDup (names (visibleC G) ++ qnames (visibleQ G));
  typed : CmdTyped (kind G) (owner G) (visibleC G) (visibleQ G) c;
  dependencies : forall n, component G c n -> NodeLocalWF n;
  shared : forall M N,
    component G c (ModuleNode M) -> component G c (ModuleNode N) ->
    module_name M = module_name N ->
    module_globals M = module_globals N /\ module_qglobals M = module_qglobals N
}.

Definition direction G := origin_name (owner G).

Definition command G c (_ : WellFormed G c) := CQDenotation.denote (direction G) c.

Definition execute G c (_ : WellFormed G c) r := eval_route r (direction G) c.

Theorem command_correspondence G c (W : WellFormed G c) i rho j :
  CQDenotation.operational (direction G) c i rho j = command G c W i j rho.
Proof.
exact (@CQDenotation.operational_denotational (direction G) c i rho j).
Qed.

Definition procedure p (_ : ProcWF p) := CQProcedures.denote_proc p.

Definition run p (_ : ProcWF p) r := run_proc r p.

Definition event p (_ : ProcWF p) := CQProbability.procedure_probability p.

Definition event_map p (_ : ProcWF p) := CQProcedures.event_kernel p.

(* A module denotes a family indexed by its actual members. *)
Definition member M (wf : ModuleWF M) p (w : Own M p) :=
  procedure p (module_wf_member M p wf (proj1 w)).

Theorem procedure_correspondence p (W : ProcWF p) args views i rho j v :
  CQProcedures.operational_proc p args views i rho j v =
    procedure p W args views i j v rho.
Proof.
exact (@CQProcedures.procedure_operational_denotational p args views i rho j v).
Qed.

Lemma enter_references p args views s start :
  enter_proc p args views s = Some start ->
  entry_references p views = Some (references start).
Proof.
unfold enter_proc, entry_references.
destruct (separatedb (all_regions views)); cbn [andb]; try discriminate.
destruct (forallb _ _); try discriminate.
destruct (bind_classical _ _); cbn [bind]; try discriminate.
destruct (bind_qargs _ _); cbn [bind]; try discriminate.
intros [= <-]; reflexivity.
Qed.

(* The dynamic checks for the current invocation are local. In particular
   entry does not require checking all unfoldings of future calls. *)
Record Compatible p args views (s : State) : Prop := {
  cells : GlobalsConform (ProcNode p) (globals s);
  live : globals_live p s;
  unique : NoDup (map fst (projT1 (heap s)));
  fresh : forall n T, live_roots s (LocalRoot n) = Some T -> lt n (fresh_id s);
  actuals : Forall2 (fun d v => HasValueType (decl_type d) v) (proc_parameters p) args;
  borrowed : Forall2 (fun d v => ViewTyped (live_roots s) v (qdecl_type d))
    (proc_qparameters p) views;
  bindings : exists start, enter_proc p args views s = Some start /\
    EnvTyped (live_roots s) (entryQ p) (references start)
}.

Theorem return_invariants p (W : ProcWF p) args views s r t v :
  Compatible p args views s -> run p W r args views s = Some (t, v) ->
  GlobalsConform (ProcNode p) (globals t) /\ HasValueType (proc_result p) v /\
  locals t = locals s /\ references t = references s /\
  projT1 (heap t) = projT1 (heap s) /\ globals_live p t.
Proof.
intros H R.
destruct (procedure_preserves r (ProcNode p) p args views s t v
  (graph_wf_shared _ W) (ReachRefl _) (proc_wf_typed p W) (cells _ _ _ _ H) R)
  as [A [B C]].
destruct (procedure_restores_views r p args views s t v R) as [D [E _]].
exact (conj A (conj C (conj B (conj D (conj E
  (global_roots_stay_live r p args views s t v (live _ _ _ _ H) R)))))).
Qed.

End TypedSemantics.

(* A record selects one typed return value at each actual member call. *)
Module CQHistory.
Import CQState CQExecution CQDenotation CQProcedures CQComposition CQKernels CQAggregation.

(**md
## Finite module histories

A history fixes each entry, its actual arguments and the recorded answer.
Once a record is fixed, later entries may already reflect earlier answers.
The operational interpretation threads the returned state through actual
calls. A mismatch contributes no successful route. The kernel composition
sums over distinct intermediate configuration indices. The path sum counts
each choice of routes, even when several choices have the same index.
*)
Record Invocation := Invoke {
  owner : ModuleObj;
  well_formed : ModuleWF owner;
  proc : Proc;
  member : Own owner proc;
  args : list Value;
  views : list View;
  returned : proc_result proc
}.

Definition answer a := Box (returned a).

Definition run a s r : option State :=
  match run_proc r (proc a) (args a) (views a) s with
  | Some (t, v) => if excluded_middle_informative (v = answer a) then Some t else None
  | None => None
  end.

Definition call a input r : option (Channel input) :=
  match procedure_instrument (proc a) (args a) (views a) input r with
  | Some (b, v) => if excluded_middle_informative (v = answer a) then Some b else None
  | None => None
  end.

Fixpoint execute (history : list Invocation) s r :=
  match history with
  | [] => if r is Atomic then Some s else None
  | a :: tail => if r is ThenDo i j
    then bind (run a s i) (fun t => execute tail t j)
    else None
  end.

Fixpoint paths (history : list Invocation) input r : option (Channel input) :=
  match history with
  | [] => if r is Atomic then skip input else None
  | a :: tail => sequence_run (call a input) (paths tail) r
  end.

Lemma run_safe a s : admissible s -> safe_family (mass s) (run a s).
Proof.
move=> P.
have [D B] := procedure_routes_safe (proc a) (args a) (views a) s P.
split.
- move=> r t.
  rewrite /run.
  case E: run_proc=> [[u v]|] //.
  case: excluded_middle_informative=> _ // [ <-].
  exact: D r u (congr1 (option_map fst) E).
- apply: (mass_shrink CQMass.countable_mass_laws _ B)=> r.
  rewrite /run.
  case E: run_proc=> [[u v]|] /=; last by rewrite lexx.
  have H := positive_weight (D r u (congr1 (option_map fst) E)).
  by case: excluded_middle_informative=> V; rewrite /= H lexx.
Qed.

Theorem execute_safe history s : admissible s -> safe_family (mass s) (execute history s).
Proof.
elim: history s=> [|a tail IH] s P.
- have E : execute [] s = (fun r => eval_route r None CSkip s) by apply: funext; case.
  rewrite E.
  exact: (all_routes_safe CQMass.countable_mass_laws PhysicalInstance.subsystem_laws
    None CSkip s P).
- have product := @product_family CQMass.countable_mass_laws _ _ _
    (run a s) (execute tail) (run_safe a P) IH.
  have E : execute (a :: tail) s = (fun r =>
    bind (as_two r) (fun ij => bind (run a s ij.1) (fun u => execute tail u ij.2))).
    by apply: funext; case.
  rewrite E.
  exact: (@pull_family CQMass.countable_mass_laws _ _ _ as_two _ inject_two product).
Qed.

Lemma call_action a input r rho :
  apply_branch rho (call a input r) = run a (build_state input rho) r.
Proof.
rewrite /call /run -procedure_action.
case: procedure_instrument=> [[b v]|] //=.
by case: excluded_middle_informative.
Qed.

Theorem paths_action history input r rho :
  apply_branch rho (paths history input r) = execute history (build_state input rho) r.
Proof.
elim: history input r rho=> [|a tail IH] input r rho.
- case: r=> //=.
  exact: skipE.
- case: r=> [|i|r|x y] //=.
  rewrite -call_action.
  exact: (@follow_simulation input rho (call a input x) (fun m => paths tail m y)
    (fun s => execute tail s y) (fun n sigma => IH n y sigma)).
Qed.

Theorem paths_summable history input output :
  summable (fun r => CQComposition.entry output (paths history input r)).
Proof.
apply: (@CQAggregation.channel_family_summable _ input (paths history input)
  (\Tr (\1 : 'End(Space input))) output).
have E : (fun r => option_map (CQState.apply_channel (\1 : 'End(Space input)))
  (paths history input r)) = execute history (build_state input \1).
  apply: funext=> r.
  exact: paths_action.
rewrite E.
exact: (execute_safe history (s := build_state input \1) (is_psdlf _)).
Qed.

Definition labels a input r := CQComposition.target (call a input r).

Definition block a input output :=
  TypedSemantics.member (owner a) (well_formed a) (proc a) (member a)
    (args a) (views a) input output (answer a).

Fixpoint compose_entries (history : list Invocation) (input output : Metadata) :
    'SO(Space input, Space output) :=
  match history with
  | [] => CQComposition.entry output (skip input)
  | a :: tail => sum (fun i : row (labels a input) =>
    compose_entries tail (key i) output :o block a input (key i))
  end.

Definition path_sum history input output := aggregate_channel (paths history input) output.

Lemma call_block a input output : aggregate_channel (call a input) output =
  block a input output.
Proof.
rewrite /block /TypedSemantics.member /TypedSemantics.procedure /denote_proc /aggregate_channel.
apply: cqstate.eq_sum=> r.
rewrite /call.
case: procedure_instrument=> [[b v]|] //=.
rewrite /result_at /=.
by case: excluded_middle_informative.
Qed.

Lemma call_summable a input output :
  summable (fun r => CQComposition.entry output (call a input r)).
Proof.
have E : (fun r => CQComposition.entry output (call a input r)) =
  (fun r => if procedure_instrument (proc a) (args a) (views a) input r is Some b
    then result_at output (answer a) b else 0).
  apply: funext=> r.
  rewrite /call.
  case: procedure_instrument=> [[b v]|] //=.
  rewrite /result_at /=.
  by case: excluded_middle_informative.
rewrite E.
exact: procedure_summable.
Qed.

Lemma post_sum a tail input output :
  summable (fun r => post output (path_sum tail) (call a input r)).
Proof.
apply: post_summable; last by move=> m; exact: paths_summable.
apply: sequence_pair_summable.
exact: (paths_summable (a :: tail) input output).
Qed.

Lemma path_cons a tail input output :
  path_sum (a :: tail) input output =
  after_first (call a input) (path_sum tail) output.
Proof.
apply: route_kernel_sequence_from_sum.
- exact: (paths_summable (a :: tail) input output).
- move=> m.
  exact: paths_summable.
Qed.

(* Regroup the first call by its output index. An empty row means that
   the recorded answer has no successful first call. *)
Lemma regroup a tail input output :
  path_sum (a :: tail) input output =
  sum (fun i : row (labels a input) => path_sum tail (key i) output :o block a input (key i)).
Proof.
rewrite path_cons /after_first.
case: (classic (inhabited (row (labels a input))))=> [[base]|empty]; last first.
- transitivity (0 : 'SO(Space input, Space output)).
  + transitivity (sum (fun _ : Route => (0 : 'SO(Space input, Space output))));
      last exact: summable_sum_cst0.
    apply: cqstate.eq_sum=> r.
    case E: (call a input r)=> [[m G]|] //.
    have H : labels a input r = Some m by rewrite /labels E.
    have [y _] := @key_complete _ _ _ (ex_intro _ r H).
    exfalso.
    exact: empty (inhabits y).
  + symmetry.
    transitivity (sum (fun _ : row (labels a input) =>
      (0 : 'SO(Space input, Space output)))); last exact: summable_sum_cst0.
    apply: cqstate.eq_sum=> y.
    exfalso.
    exact: empty (inhabits y).
pose f r := epsilon (inhabits base) (fun y => labels a input r = Some (key y)).
have M r m (H : labels a input r = Some m) : key (f r) = m.
  have [y E] := @key_complete _ _ _ (ex_intro _ r H).
  have Q : labels a input r = Some (key (f r)).
    rewrite /f.
    apply epsilon_spec.
    exists y.
    by rewrite E.
  by move: Q; rewrite H; case.
have S := post_sum a tail input output.
rewrite -(cqstate.sdlet_sum f (Summable.build S)).
apply: cqstate.eq_sum=> y; rewrite /cqstate.sdlet_def.
rewrite -call_block /aggregate_channel -sum_precompose; first exact: call_summable.
apply: cqstate.eq_sum=> r.
rewrite /cqstate.sunit_def.
case E: (call a input r)=> [[m G]|].
- have H : key (f r) = m by apply: M; rewrite /labels E.
  subst m.
  case: eqP=> [L|L].
  + subst y.
    by rewrite channel_at_self /= E.
  + have N : key (f r) <> key y by move=> /key_inj H; apply: L; symmetry.
    by rewrite (channel_at_different G N) comp_so0r.
- by case: eqP=> _; rewrite /= ?E /post comp_so0r.
Qed.

Theorem history_equivalence history input output :
  path_sum history input output = compose_entries history input output.
Proof.
elim: history input=> [|a tail IH] input.
- rewrite /path_sum /aggregate_channel.
  transitivity (sum (cqstate.sunit_def Atomic (CQComposition.entry output (skip input))));
    last exact: cqstate.sunit_sum.
  by apply: cqstate.eq_sum=> r; case: r.
- rewrite regroup /=.
  apply: cqstate.eq_sum=> i.
  by rewrite IH.
Qed.

Theorem history_action history input rho output :
  aggregate_state (execute history (build_state input rho)) output =
  compose_entries history input output rho.
Proof.
rewrite -history_equivalence /path_sum.
rewrite (@CQAggregation.aggregate_apply _ input (paths history input) output rho
  (paths_summable history input output)) /aggregate_state.
apply: cqstate.eq_sum=> r.
rewrite -paths_action /apply_branch.
by case: (paths history input r).
Qed.

Theorem history_cp history input output :
  compose_entries history input output \is cpmap.
Proof.
rewrite -history_equivalence.
apply: CQAggregation.aggregate_channel_positive.
exact: paths_summable.
Qed.

Theorem history_mass history input rho xs : rho \is psdlf -> NoDup xs ->
  CQAggregation.finite_mass (fun j => compose_entries history input j rho) xs <= \Tr rho.
Proof.
move=> P D.
have E : (fun j => compose_entries history input j rho) =
  aggregate_state (execute history (build_state input rho)).
  apply: functional_extensionality_dep=> j.
  symmetry.
  exact: history_action.
rewrite E.
exact: CQAggregation.aggregate_mass_bound
  (@execute_safe history (build_state input rho) P) D.
Qed.

Section Indexed.
Variables (X Y : choiceType) (inputs : X -> Metadata) (outputs : Y -> Metadata).
Hypothesis D : injective outputs.

Lemma history_contract history x rho : rho \is psdlf ->
  Kernels.trace_bound (fun y => \Tr (compose_entries history (inputs x) (outputs y) rho))
    (\Tr rho).
Proof.
move=> P a.
rewrite /psum -big_enum.
have B := @history_mass history (inputs x) rho _ P (enumerated a D).
apply: (le_trans _ B); rewrite le_eqVlt.
apply/orP; left; apply/eqP.
rewrite /CQAggregation.finite_mass.
by elim: (enum {: a})=> [|y ys IH]; rewrite ?big_nil ?big_cons /= ?IH.
Qed.

Definition history_kernel history : Kernels.Kernel (source inputs) (CQKernels.target outputs) :=
  @Kernels.Pack (source inputs) (CQKernels.target outputs)
    (fun x y => compose_entries history (inputs x) (outputs y))
    (fun x y => history_cp history (inputs x) (outputs y))
    (fun x rho => @history_contract history x rho).

End Indexed.

Definition response a input (i : row (labels a input)) := (key i, answer a).

Lemma response_inj a input : injective (@response a input).
Proof.
move=> i j [E].
exact: key_inj E.
Qed.

Definition entry_kernel a input :=
  CQKernels.procedure (fun _ : unit => input) (proc a) (args a) (views a)
    (@response_inj a input).

Theorem composition_summable a tail input output :
  summable (fun i : row (labels a input) =>
    compose_entries tail (key i) output :o block a input (key i)).
Proof.
have D : injective (fun _ : unit => output) by move=> [] [].
exact: (Kernels.terms (entry_kernel a input)
  (@history_kernel _ _ (@key _ (labels a input)) _ D tail) tt tt).
Qed.

Theorem history_compose a tail input (Y : choiceType) (outputs : Y -> Metadata)
    (D : injective outputs) y :
  path_sum (a :: tail) input (outputs y) =
  Kernels.compose (entry_kernel a input)
    (@history_kernel _ _ (@key _ (labels a input)) outputs D tail) tt y.
Proof.
rewrite history_equivalence.
reflexivity.
Qed.

Definition mixed history d (nr : nat * Route) :=
  bind (input_run d nr.1) (fun s => execute history s nr.2).

Lemma mixed_safe history d : safe_family 1 (mixed history d).
Proof.
exact: (@product_family CQMass.countable_mass_laws _ _ 1
  (input_run d) (execute history) (input_safe d) (execute_safe history)).
Qed.

Definition output_state history d :=
  CQAggregation.of_branches (mixed_safe history d) (lexx 1).

Theorem mixed_history history d output :
  density (output_state history d) output = apply_kernel (compose_entries history) d output.
Proof.
change (aggregate_state (mixed history d) output =
  apply_kernel (compose_entries history) d output).
have H := state_family_summable output (mixed_safe history d).
rewrite /aggregate_state (coupling.sum_curry H).
apply: cqstate.eq_sum=> n.
rewrite /mixed /input_run /=.
case: (input_label d n)=> [input|] /=; last exact: summable_sum_cst0.
exact: history_action.
Qed.

Lemma empty_action input output rho :
  compose_entries [] input output rho = state_at output (build_state input rho).
Proof.
by rewrite /compose_entries /CQComposition.entry /skip channel_at_apply
  /CQState.apply_channel /= id_soE.
Qed.

Theorem empty_history d : density (output_state [] d) = density d.
Proof.
apply: functional_extensionality_dep=> output.
rewrite mixed_history -(input_reconstruct d output) /apply_kernel /aggregate_state.
apply: cqstate.eq_sum=> n.
rewrite /input_run.
case: (input_label d n)=> [input|] //=.
exact: empty_action.
Qed.

End CQHistory.

(* Pack the actual finite-depth kernels over all procedure invocations.
   Each row has its own choice of output labels. The simultaneous join
   therefore places no smallness restriction on a procedure or a value. *)
Module NativeLimits.
Import CQState CQRecursion CQKernels.

Section Stages.
Variables (X Y : Kernels.Index) (K : Kernels.Kernel X Y).
Variable F : nat -> Kernels.Raw X Y.
Hypothesis limit : forall x y, IncreasingLimit (fun n => F n x y) (K x y).

Lemma stage_bound n x rho : rho \is psdlf ->
  Kernels.trace_bound (fun y => \Tr (F n x y rho)) (\Tr rho).
Proof.
move=> P A; apply: (le_trans _ (Kernels.contract K (x := x) P A)).
rewrite /psum; apply: ler_sum=> i _.
have L := stage_upper (limit x (val i)) n.
apply: lef_trlf.
rewrite -subv_ge0 -opp_soE -add_soE -psdlfE.
rewrite -subv_ge0 geso0_cpE in L.
exact (cp_psdP (CPMap_Build L) P).
Qed.

Definition stage n : Kernels.Kernel X Y :=
  @Kernels.Pack X Y (F n) (fun x y => stage_cp (limit x y) n) (@stage_bound n).

Lemma chain : Kernels.increasing stage.
Proof.
move=> m n mn x y.
exact (stage_mono (limit x y) mn).
Qed.

Lemma recover : Kernels.sup chain = K.
Proof.
apply: Kernels.ext=> x y.
exact (stage_limit (limit x y)).
Qed.

End Stages.

Section Commands.
Variables (o : option Name) (c : Cmd) (x : Metadata).

Definition command n := @stage _ _ (command_row o c x)
  (fun l _ i => command_kernel l o c x (key i))
  (fun _ i => command_limit o c x (key i)) n.

Lemma command_chain : Kernels.increasing command.
Proof.
exact: chain.
Qed.

Theorem command_sup : Kernels.sup command_chain = command_row o c x.
Proof.
apply: Kernels.ext=> u i.
exact (stage_limit (command_limit o c x (key i))).
Qed.

End Commands.

Record Invocation := Call {
  proc : Proc;
  args : list Value;
  views : list View;
  input : Metadata
}.

Definition entries (a : Invocation) := source (fun _ : unit => input a).

Definition exits (a : Invocation) := returns (@key _
  (procedure_labels (proc a) (args a) (views a) (input a))).

Definition denotation : Kernels.Family entries exits := fun a =>
  procedure_row (proc a) (args a) (views a) (input a).

Definition unfolding n : Kernels.Family entries exits := fun a =>
  @stage _ _ (denotation a)
    (fun l _ i => procedure_kernel l (proc a) (args a) (views a) (input a)
      (fst (key i)) (snd (key i)))
    (fun _ i => procedure_limit (proc a) (args a) (views a) (input a)
      (fst (key i)) (snd (key i))) n.

Lemma procedure_chain : Kernels.chain unfolding.
Proof.
move=> a.
exact: chain.
Qed.

Theorem procedure_sup : Kernels.join procedure_chain = denotation.
Proof.
apply: functional_extensionality_dep=> a.
apply: Kernels.ext=> u i.
exact (stage_limit (procedure_limit (proc a) (args a) (views a) (input a)
  (fst (key i)) (snd (key i)))).
Qed.

Theorem procedure_lub Q :
  Kernels.refines denotation Q <-> forall n, Kernels.refines (unfolding n) Q.
Proof.
rewrite -procedure_sup; split.
- move=> H n a.
  exact: Kernels.below_trans (Kernels.upper (@procedure_chain a) n) (H a).
- move=> H a.
  apply: Kernels.lub=> n.
  exact: H n a.
Qed.

Theorem zero_stage a : unfolding 0%N a = Kernels.zero (entries a) (exits a).
Proof.
apply: Kernels.ext=> u i.
exact (procedure_zero (proc a) (args a) (views a) (input a)
  (fst (key i)) (snd (key i))).
Qed.

(* A row label certifies an actual terminating computation. Restricting
   the row to that label space neither identifies returns nor invents one. *)
Theorem represented a (i : exits a) rho :
  exists sigma, run_proc (val i) (proc a) (args a) (views a) (build_state (input a) rho) =
    Some (build_state (fst (key i)) sigma, snd (key i)).
Proof.
rewrite -CQProcedures.procedure_action.
move: (key_valid i); rewrite /procedure_labels.
case: CQProcedures.procedure_instrument=> [[[m E] v]|] //.
move=> [ <-].
exists (E rho).
by [].
Qed.

End NativeLimits.

(* An external call provides a return instrument before assignment. The
   procedures in CQRecursion first run a body, then leave the activation.
   The two conventions agree even when the destination cannot be written. *)
Module CQSafe.
Import CQState CQExecution CQDenotation CQProcedures CQRecursion.

Definition Replies :=
  forall (p : Proc) (args : list Value) (views : list View) (input : Metadata),
    Route -> ReturnBranch input.

Definition reply_write o dst input (b : ReturnBranch input) : Branch input :=
  match b with
  | Some (op, v) => follow (Some op) (classical (write_value o dst v))
  | None => None
  end.

Arguments reply_write o dst input b : clear implicits.

Definition dispatch (R : Replies) o dst p es rs : Instrument := fun m r =>
  match r with
  | Nested a =>
    take args <- values_of o (build_state m 0) es in
    take views <- checked_registers (meta_references m) rs in
    reply_write o dst m (R p args views m a)
  | _ => None
  end.

Fixpoint run (R : Replies) (o : option Name) (c : Cmd) : Instrument :=
  match c with
  | CSkip => deterministic skip
  | CAbort => empty
  | CSeq a b => sequence (run R o a) (run R o b)
  | CBlock a => scope (run R o a)
  | CDeclare d e => deterministic (classical (declare_value d e o))
  | CAssign dst e => deterministic (assignment o dst e)
  | CSample T dst e => outcomes (sample T o dst e)
  | CIf e a b => conditional o e (run R o a) (run R o b)
  | CWhile e a => fun m r => loop o e (run R o a) r m
  | CCall dst p es rs => dispatch R o dst p es rs
  | CQuantumDeclare d => deterministic (fresh d)
  | CQuantumInit q e => deterministic (initialize o q e)
  | CQuantumApply e q => deterministic (gate o e q)
  | CMeasure out dst e q => outcomes (measure o out dst e q)
  end.

Definition lift (R : Replies) : Replies :=
  invoke (fun p => run R (owner_name p) (proc_body p)).

Definition SafeEnv (R : Replies) :=
  forall p args views input (rho : 'End(Space input)), rho \is psdlf ->
    safe_family (\Tr rho) (fun r => option_map fst (apply_return rho
      (R p args views input r))).

Definition execute (A : Instrument) (s : State) r :=
  @apply_branch (reify_state s) (projT2 (heap s)) (A (reify_state s) r).

Lemma execute_build A m rho r :
  execute A (build_state m rho) r = apply_branch rho (A m r).
Proof.
by case: m rho.
Qed.

Lemma execute_safe A s : Safe A -> admissible s -> safe_family (mass s) (execute A s).
Proof.
case: s=> g l q [L rho] j V P.
exact: (@V (Meta g l q L j) rho P).
Qed.

Lemma empty_safe : Safe empty.
Proof.
move=> m rho P.
exact: none_family CQMass.countable_mass_laws _ _ (psdlf_trlf P).
Qed.

Lemma instrument_family o c : Safe (instrument o c).
Proof.
move=> m rho P.
exact: @CQDenotation.instrument_safe _ _ _ _ P.
Qed.

Lemma sequence_safe A B : Safe A -> Safe B -> Safe (sequence A B).
Proof.
move=> V W m rho P.
pose run i := apply_branch rho (A m i).
have E : (fun r => apply_branch rho (sequence A B m r)) =
  (fun r => bind (as_two r) (fun ij =>
    bind (run ij.1) (fun s => execute B s ij.2))).
  apply: funext=> r.
  case: r=> [|i|r|i j] //=.
  apply: follow_simulation=> n sigma.
  exact: esym (@execute_build B n sigma j).
rewrite E.
apply: (@pull_family CQMass.countable_mass_laws _ _ _ as_two _ inject_two).
exact: (@product_family CQMass.countable_mass_laws _ _ _ run (execute B)
  (V m rho P) (fun s => @execute_safe B s W)).
Qed.

Definition scoped (A : Instrument) : Instrument :=
  fun m r => follow (A m r) (exit m).

Lemma scoped_safe A : Safe A -> Safe (scoped A).
Proof.
move=> V m rho P.
pose close := scope_exit (build_state m rho).
have E : (fun r => apply_branch rho (scoped A m r)) =
  (fun r => bind (apply_branch rho (A m r)) close).
  apply: funext=> r.
  apply: follow_simulation=> n sigma.
  exact: exitE.
rewrite E.
apply: (@map_family CQMass.countable_mass_laws _ _ _ close (V m rho P)).
exact: (@exit_mass PhysicalInstance.subsystem_laws (build_state m rho)).
Qed.

Lemma scope_safe A : Safe A -> Safe (scope A).
Proof.
move=> V m rho P.
have E : (fun r => apply_branch rho (scope A m r)) =
  (fun r => bind (as_nested r) (fun i => apply_branch rho (scoped A m i))).
  by apply: funext; case.
rewrite E.
exact: (@pull_family CQMass.countable_mass_laws _ _ _ as_nested _ inject_nested
  (@scoped_safe A V m rho P)).
Qed.

Lemma conditional_safe o e A B : Safe A -> Safe B -> Safe (conditional o e A B).
Proof.
move=> V W m rho P.
case H: (typed_value bool o (build_state m 0) e)=> [b|].
- have E : conditional o e A B m = scope (if b then A else B) m.
    by apply: funext=> r; case: r=> [|i|r|i j]; rewrite /conditional ?H.
  rewrite E.
  apply: scope_safe P.
  by case: b H E.
- have E : conditional o e A B m = empty m.
    by apply: funext=> r; case: r=> [|i|r|i j]; rewrite /conditional ?H.
  rewrite E.
  exact: empty_safe P.
Qed.

Lemma loop_step_safe o e A B : Safe A -> Safe B -> Safe (loop_step o e A B).
Proof.
move=> V W m rho P.
case H: (typed_value bool o (build_state m 0) e)=> [[|]|].
- have E : loop_step o e A B m = sequence (scoped A) B m.
    by apply: funext=> r; case: r=> [|i|r|i j]; rewrite /loop_step ?H.
  rewrite E.
  exact: (@sequence_safe _ _ (scoped_safe V) W m rho P).
- have E : loop_step o e A B m = instrument o CSkip m.
    by apply: funext=> r; case: r=> [|i|r|i j]; rewrite /loop_step ?H.
  rewrite E.
  exact: @CQDenotation.instrument_safe _ _ _ _ P.
- have E : loop_step o e A B m = empty m.
    by apply: funext=> r; case: r=> [|i|r|i j]; rewrite /loop_step ?H.
  rewrite E.
  exact: empty_safe P.
Qed.

Lemma loop_iter_safe n o e A : Safe A -> Safe (loop_iter n o e A).
Proof.
move=> V.
elim: n=> [|n IH]; first exact: empty_safe.
exact: loop_step_safe V IH.
Qed.

Lemma depth_height r : (CQWhile.depth r <= height r)%N.
Proof.
elim: r=> [|i|r IH|r IH t J] //=.
exact: leq_trans J (leq_maxr _ _).
Qed.

Lemma loop_safe o e A : Safe A -> Safe (fun m r => loop o e A r m).
Proof.
move=> V m rho P.
have S n := @loop_iter_safe n o e A V m rho P.
have E n r : (height r <= n)%N ->
  apply_branch rho (loop_iter n o e A m r) = apply_branch rho (loop o e A r m).
  by move=> H; rewrite CQWhile.loop_cutoff (leq_trans (depth_height r) H).
split.
- move=> r t H.
  apply: ((S (height r)).1 r t).
  by rewrite E.
- split.
  + move=> r.
    rewrite -(E _ r (leqnn _)).
    exact: (S (height r)).2.1.
  + move=> J.
    pose n := max_height (enum_fset J).
    apply: (le_trans _ ((S n).2.2 J)).
    rewrite /psum.
    apply: ler_sum=> r _.
    by rewrite E //; exact: member_height (valP r).
Qed.

(* A procedure first evaluates its return expression, then restores the
   caller. An assignment to the caller's destination is a separate step. *)
Definition finish p before done :=
  bind (typed_value (proc_result p) (owner_name p) done (proc_return p))
    (fun x => bind (return_to before done) (fun t => Some (t, Box x))).

Lemma invoke_action P p args views input r rho :
  apply_return rho (invoke P p args views input r) =
  bind (enter_proc p args views (build_state input rho))
    (fun s => bind (execute (P p) s r) (finish p (build_state input rho))).
Proof.
rewrite /invoke -entryE.
apply: follow_return_simulation=> m sigma.
rewrite execute_build.
apply: follow_return_simulation=> n tau.
exact: (@finish_proc_action p input n tau rho).
Qed.

Definition assign o dst (b : State * Value) := write_value o dst (snd b) (fst b).

Lemma reply_write_action o dst input (b : ReturnBranch input) rho :
  apply_branch rho (reply_write o dst input b) = bind (apply_return rho b) (assign o dst).
Proof.
case: b=> [[op v]|] //=.
apply: (@follow_simulation input rho (Some op) _ (write_value o dst v)).
move=> n sigma.
exact: classical_writeE.
Qed.

Lemma reply_follow o dst input (b : Branch input) next :
  reply_write o dst input (follow_return b next) =
  follow b (fun n => reply_write o dst n (next n)).
Proof.
case: b=> [[m E]|] //=.
case: (next m)=> [[[k F] v]|] //=.
case: classical=> [[u G]|] //=.
f_equal; f_equal.
apply: val_inj.
apply/superopP=> rho.
by rewrite /= !comp_soE.
Qed.

Lemma reply_finish o dst p before done :
  reply_write o dst done (finish_proc p before done) = call_finish o dst p before done.
Proof.
rewrite /finish_proc /call_finish.
case: typed_value=> [x|] //=.
by case: (restore before done).
Qed.

Lemma reply_invoke P o dst p args views input r :
  reply_write o dst input (invoke P p args views input r) =
  follow (entry p args views input)
    (fun m => follow (P p m r) (call_finish o dst p input)).
Proof.
rewrite /invoke reply_follow.
f_equal.
apply: functional_extensionality_dep=> m.
rewrite reply_follow.
f_equal.
apply: functional_extensionality_dep=> n.
exact: reply_finish.
Qed.

Lemma dispatch_invoke P o dst p es rs :
  dispatch (invoke P) o dst p es rs = call o dst p es rs (P p).
Proof.
apply: functional_extensionality_dep=> m.
apply: funext=> r.
case: r=> [|i|r|i j] //=.
rewrite /dispatch /call.
case: values_of=> [args|] //=.
case: checked_registers=> [views|] //=.
exact: reply_invoke.
Qed.

Theorem run_invoke P o c : run (invoke P) o c = interpret P o c.
Proof.
induction c; cbn [run interpret]; rewrite ?IHc ?IHc1 ?IHc2; try reflexivity.
exact: dispatch_invoke.
Qed.

Theorem lift_invoke P : lift (invoke P) = invoke (Phi P).
Proof.
rewrite /lift /Phi.
f_equal.
apply: funext=> p.
exact: run_invoke.
Qed.

Lemma assign_safe b (f : Route -> option (State * Value)) o dst :
  safe_family b (fun r => option_map fst (f r)) ->
  safe_family b (fun r => bind (f r) (assign o dst)).
Proof.
move=> [A B].
split.
- move=> r t.
  case E: (f r)=> [[u v]|] //=.
  move=> /Execution.write_heap H.
  rewrite /admissible H.
  exact: A r u (congr1 (option_map fst) E).
- apply: (mass_shrink CQMass.countable_mass_laws _ B)=> r.
  case E: (f r)=> [[u v]|] /=; last by rewrite lexx.
  have H := positive_weight (A r u (congr1 (option_map fst) E)).
  rewrite /assign /=.
  case W: write_value=> [t|] /=; last by rewrite H lexx.
  by rewrite /mass (Execution.write_heap _ _ _ _ W) -/(mass u) H lexx.
Qed.

Lemma dispatch_safe R o dst p es rs :
  SafeEnv R -> Safe (dispatch R o dst p es rs).
Proof.
move=> V m rho P.
pose called i := bind (values_of o (build_state m 0) es)
  (fun args => bind (checked_registers (meta_references m) rs)
    (fun views => bind (apply_return rho (R p args views m i)) (assign o dst))).
have E : (fun r => apply_branch rho (dispatch R o dst p es rs m r)) =
  (fun r => bind (as_nested r) called).
  apply: funext=> r.
  case: r=> [|j|i|x y] //=.
  rewrite /dispatch /called.
  case: values_of=> [args|] //=.
  case: checked_registers=> [views|] //=.
  exact: reply_write_action.
rewrite E.
apply: (@pull_family CQMass.countable_mass_laws _ _ _ as_nested _ inject_nested).
rewrite /called.
case: values_of=> [args|] /=;
  last exact: none_family CQMass.countable_mass_laws _ _ (psdlf_trlf P).
case: checked_registers=> [views|] /=;
  last exact: none_family CQMass.countable_mass_laws _ _ (psdlf_trlf P).
exact: assign_safe (V p args views m rho P).
Qed.

Lemma leaf_safe R o c : (forall Q, run R o c = run Q o c) -> Safe (run R o c).
Proof.
move=> E.
rewrite (E (invoke solution)) run_invoke solution_interpret.
exact: instrument_family.
Qed.

Theorem run_safe R o c : SafeEnv R -> Safe (run R o c).
Proof.
move=> V.
induction c; try (apply leaf_safe; reflexivity).
- exact: sequence_safe IHc1 IHc2.
- exact: scope_safe IHc.
- exact: conditional_safe IHc1 IHc2.
- exact: loop_safe IHc.
- exact: dispatch_safe V.
Qed.

Theorem interpret_safe P o c : SafeEnv (invoke P) -> Safe (interpret P o c).
Proof.
rewrite -run_invoke.
exact: run_safe.
Qed.

Lemma finish_mass p s t : preserves t (option_map fst (finish p s t)).
Proof.
rewrite /finish.
case: typed_value=> [x|] //=.
have E : option_map fst (bind (return_to s t) (fun u => Some (u, Box x))) = return_to s t
  by case: return_to.
rewrite E.
exact: return_mass PhysicalInstance.subsystem_laws s t.
Qed.

Theorem invoke_safe P : (forall p, Safe (P p)) -> SafeEnv (invoke P).
Proof.
move=> V p args views m rho H.
pose s := build_state m rho.
have E : (fun r => option_map fst (apply_return rho (invoke P p args views m r))) =
  (fun r => bind (enter_proc p args views s) (fun t =>
    bind (execute (P p) t r) (fun u => option_map fst (finish p s u)))).
  apply: funext=> r.
  rewrite invoke_action /s.
  by case: enter_proc=> [t|] //=; case: execute.
rewrite E.
case U: enter_proc=> [t|] /=;
  last exact: none_family CQMass.countable_mass_laws _ _ (psdlf_trlf H).
have L := enter_heap _ _ _ _ U.
have Q : admissible t by rewrite /admissible L.
have M : mass t = \Tr rho by rewrite /mass L.
rewrite -M.
apply: (@map_family CQMass.countable_mass_laws _ _ _ _ (execute_safe (V p) Q)).
exact: finish_mass.
Qed.

Theorem lift_safe R : SafeEnv R -> SafeEnv (lift R).
Proof.
move=> V.
apply: invoke_safe=> p.
exact: run_safe V.
Qed.

Theorem phi_safe P : SafeEnv (invoke P) -> SafeEnv (invoke (Phi P)).
Proof.
rewrite -lift_invoke.
exact: lift_safe.
Qed.

Theorem approx_safe n : SafeEnv (invoke (approx n)).
Proof.
elim: n=> [|n IH]; last exact: phi_safe IH.
apply: invoke_safe=> p.
exact: empty_safe.
Qed.

Theorem solution_safe : SafeEnv (invoke solution).
Proof.
move=> p args views input rho H.
exact: (@procedure_safe p args views input rho H).
Qed.

Definition empty_replies : Replies := fun _ _ _ _ _ => None.

Lemma empty_replies_safe : SafeEnv empty_replies.
Proof.
move=> p args views m rho P.
exact: none_family CQMass.countable_mass_laws _ _ (psdlf_trlf P).
Qed.

Lemma invoke_empty : invoke (approx 0) = empty_replies.
Proof.
apply: functional_extensionality_dep=> p.
apply: funext=> args.
apply: funext=> views.
apply: functional_extensionality_dep=> m.
apply: funext=> r.
by rewrite /invoke; case: entry=> [[n E]|].
Qed.

Theorem lift_solution : lift (invoke solution) = invoke solution.
Proof.
by rewrite lift_invoke solution_fixed.
Qed.

End CQSafe.

(**md
## Countable presentations of procedure kernels

Each row consists of completely positive blocks indexed by pairs of a
configuration and a return value. A finite trace bound and countable
support are sufficient to present any such row by routes. The coding
uses a single representative per pair. A common support for a chain
assigns the same route to each pair at all stages, including zero blocks.
*)
Module CQPresent.
Import CQState CQExecution CQDenotation CQProcedures CQAggregation CQKernels CQSafe.

Definition Family :=
  forall (p : Proc) (args : list Value) (views : list View) (input output : Metadata),
    Value -> 'SO(Space input, Space output).

Definition blocks (R : Replies) : Family := fun p args views input output v =>
  sum (fun r => if R p args views input r is Some b then result_at output v b else 0).

Definition Positive (K : Family) :=
  forall p args views x y v, K p args views x y v \is cpmap.

Definition Bounded (K : Family) :=
  forall p args views x rho xs, rho \is psdlf -> NoDup xs ->
    return_mass (fun y v => K p args views x y v rho) xs <= \Tr rho.

Definition Supported (K : Family) :=
  forall p args views x, exists label : nat -> option (Metadata * Value),
    forall y v, K p args views x y v <> 0 -> exists n, label n = Some (y, v).

Definition Valid (K : Family) := Positive K /\ Bounded K /\ Supported K.

Section Aggregation.
Variable R : Replies.
Hypothesis V : SafeEnv R.

Lemma blocks_summable p args views x y v :
  summable (fun r => if R p args views x r is Some b then result_at y v b else 0).
Proof.
apply: return_summable; apply: V; exact: is_psdlf.
Qed.

Lemma blocks_positive : Positive (blocks R).
Proof.
move=> p args views x y v.
apply: (Kernels.sum_cp (blocks_summable p args views x y v))=> r.
case: (R p args views x r)=> [b|] /=; last exact: is_cpmap.
exact: result_at_cp.
Qed.

Definition tagged_run p args views x rho r :=
  option_map with_value (apply_return rho (R p args views x r)).

Arguments tagged_run p args views x rho r : clear implicits.

Lemma tagged_run_safe p args views x rho : rho \is psdlf ->
  safe_family (\Tr rho) (tagged_run p args views x rho).
Proof.
move=> P.
have [A B] := @V p args views x rho P.
split.
- move=> r t.
  rewrite /tagged_run.
  case E: apply_return=> [[s v]|] //= [ <-].
  exact: A r s (congr1 (option_map fst) E).
- have E : (fun r => result_mass (tagged_run p args views x rho r)) =
    (fun r => result_mass (option_map fst (apply_return rho (R p args views x r)))).
  apply: funext=> r.
  rewrite /tagged_run.
  by case: apply_return=> [[s v]|].
  by rewrite E.
Qed.

Lemma blocks_action p args views x rho y v :
  blocks R p args views x y v rho =
  aggregate_state (tagged_run p args views x rho) (tag y v).
Proof.
rewrite /blocks Kernels.sum_apply; first exact: blocks_summable.
rewrite /aggregate_state /tagged_run.
apply: cqstate.eq_sum=> r.
case: (R p args views x r)=> [b|] /=; last by rewrite soE.
rewrite result_at_apply.
symmetry.
exact: tag_at.
Qed.

Lemma blocks_bounded : Bounded (blocks R).
Proof.
move=> p args views x rho xs P D.
have Q : return_mass (fun y v => blocks R p args views x y v rho) xs =
  finite_mass (aggregate_state (tagged_run p args views x rho)) (List.map tagged xs).
  clear D.
  elim: xs=> [|[m v] xs IH] //=.
  rewrite /return_mass /finite_mass /= in IH *.
  by rewrite IH blocks_action.
rewrite Q.
exact: aggregate_mass_bound (@tagged_run_safe p args views x rho P)
  (distinct_map tagged_inj D).
Qed.

Lemma blocks_supported : Supported (blocks R).
Proof.
move=> p args views x.
exists (fun n => match @choice.unpickle (Countable.clone Route _) n with
  | Some r => match R p args views x r with
    | Some (existT y _, v) => Some (y, v)
    | None => None end
  | None => None end).
move=> y v nonzero.
apply: NNPP=> absent.
apply: nonzero.
rewrite /blocks.
transitivity (sum (fun _ : Route => (0 : 'SO(Space x, Space y))));
  last exact: summable_sum_cst0.
apply: cqstate.eq_sum=> r.
case E: (R p args views x r)=> [[[m F] w]|] //=.
rewrite /result_at /=.
case: excluded_middle_informative=> [H|N] //.
apply: CQComposition.channel_at_different=> equal.
apply: absent.
exists (choice.pickle r).
by rewrite choice.pickleK E H equal.
Qed.

Theorem blocks_valid : Valid (blocks R).
Proof.
split; first exact: blocks_positive.
split; [exact: blocks_bounded | exact: blocks_supported].
Qed.

End Aggregation.

(* A support enumeration may repeat a value. Keep a single representative
   for each pair of a configuration index and a return value. *)
Section Selection.
Variable labels : Route -> option (Metadata * Value).

Definition select (r : Route) : option (row labels) :=
  if asboolP (keep labels r) is ReflectT H then Some (exist _ r H) else None.

Lemma select_val r i : select r = Some i -> val i = r.
Proof.
rewrite /select.
by case: asboolP=> [H|N] // [ <-].
Qed.

Lemma selectK (i : row labels) : select (val i) = Some i.
Proof.
case: i=> r H.
rewrite /select /=.
case: asboolP=> [G|N]; last by exfalso; exact: N H.
congr (Some _).
exact: val_inj.
Qed.

Lemma select_partial : PartialInjection select.
Proof.
move=> i j k /select_val E /select_val F.
by rewrite -E -F.
Qed.

End Selection.

Section Presentation.
Variable K : Family.
Hypothesis V : Valid K.

Definition enumeration p args views x :=
  epsilon (inhabits (fun _ : nat => @None (Metadata * Value)))
    (fun label => forall y v, K p args views x y v <> 0 ->
      exists n : nat, label n = Some (y, v)).

Definition labels p args views x (r : Route) :=
  if r is OutcomeIndex n then enumeration p args views x n else None.

Lemma covers p args views x y v : K p args views x y v <> 0 ->
  exists i : row (labels p args views x), key i = (y, v).
Proof.
move=> N.
apply: key_complete.
have E : forall y v, K p args views x y v <> 0 ->
  exists n, enumeration p args views x n = Some (y, v).
  exact: epsilon_spec _ _ (proj2 (proj2 V) p args views x).
have [n H] := E y v N.
by exists (OutcomeIndex n).
Qed.

End Presentation.

Section Coding.
Variables (K G : Family).
Hypothesis V : Valid K.
Hypothesis covers_all : forall p args views x y v, K p args views x y v <> 0 ->
  exists i : row (labels G p args views x), key i = (y, v).

Definition branch p args views x (i : row (labels G p args views x)) : Channel x * Value :=
  (existT _ (fst (key i))
    (CPMap_Build (proj1 V p args views x (fst (key i)) (snd (key i)))), snd (key i)).

Definition code : Replies := fun p args views x r =>
  option_map (@branch p args views x) (select (labels G p args views x) r).

Section Local.
Variables (p : Proc) (args : list Value) (views : list View) (x : Metadata).

Definition piece rho (i : row (labels G p args views x)) :=
  CQState.apply_channel rho (fst (branch i)).

Lemma piece_trace rho i :
  mass (piece rho i) = \Tr (K p args views x (fst (key i)) (snd (key i)) rho).
Proof.
reflexivity.
Qed.

Lemma piece_safe rho : rho \is psdlf ->
  safe_family (\Tr rho) (fun i => Some (piece rho i)).
Proof.
move=> P.
have H i : admissible (piece rho i).
  exact (cp_psdP (CPMap_Build (proj1 V p args views x (fst (key i)) (snd (key i)))) P).
split.
- by move=> i t [ <-].
- split=> [i|F]; first exact: positive_weight (H i).
  rewrite /psum -big_enum.
  have B := @proj1 _ _ (proj2 V) p args views x rho _ P (enumerated F (@key_inj _ _)).
  apply: (le_trans _ B); rewrite le_eqVlt.
  apply/orP; left; apply/eqP.
  rewrite /return_mass.
  by elim: (enum {: F})=> [|i l IH]; rewrite ?big_nil ?big_cons /= ?IH.
Qed.

Lemma coded_safe rho : rho \is psdlf ->
  safe_family (\Tr rho)
    (fun r => option_map fst (apply_return rho (code p args views x r))).
Proof.
move=> P.
have E : (fun r => option_map fst (apply_return rho (code p args views x r))) =
  (fun r => bind (select (labels G p args views x) r) (fun i => Some (piece rho i))).
  apply: funext=> r.
  rewrite /code.
  by case: select.
rewrite E.
exact: (@pull_family CQMass.countable_mass_laws _ _ _ _ _
  (@select_partial _) (piece_safe P)).
Qed.

Lemma selected_eq y v (i : row (labels G p args views x)) :
  key i = (y, v) -> result_at y v (branch i) = K p args views x y v.
Proof.
move=> E.
rewrite /branch E /result_at.
cbn [fst snd].
case: excluded_middle_informative=> [H|N]; last by exfalso; apply: N.
by rewrite CQComposition.channel_at_self.
Qed.

Lemma selected_other y v (i : row (labels G p args views x)) :
  key i <> (y, v) -> result_at y v (branch i) = 0.
Proof.
rewrite /branch.
case: (key i)=> [m w] N.
rewrite /result_at.
cbn [fst snd].
case: excluded_middle_informative=> [H|D] //.
apply: CQComposition.channel_at_different=> E.
by apply: N; rewrite E H.
Qed.

Lemma coded_eq y v : blocks code p args views x y v = K p args views x y v.
Proof.
rewrite /blocks /code.
case: (classic (exists i : row (labels G p args views x), key i = (y, v)))=> [[i E]|absent].
- transitivity (sum (cqstate.sunit_def (val i) (K p args views x y v)));
    last exact: cqstate.sunit_sum.
  apply: cqstate.eq_sum=> r.
  rewrite /cqstate.sunit_def.
  case: eqP=> [H|N].
  + subst r.
    rewrite selectK.
    exact: selected_eq E.
  + case S: select=> [j|] //=.
    apply: selected_other=> H.
    have Q : j = i by apply: key_inj; rewrite H E.
    apply: N.
    by rewrite -Q (select_val S).
- have Z : K p args views x y v = 0.
    apply: NNPP=> N.
    exact: absent (covers_all N).
  rewrite Z.
  transitivity (sum (fun _ : Route => (0 : 'SO(Space x, Space y))));
    last exact: summable_sum_cst0.
  apply: cqstate.eq_sum=> r.
  case: select=> [i|] //=.
  apply: selected_other=> H.
  apply: absent.
  by exists i.
Qed.

End Local.

Theorem code_safe : SafeEnv code.
Proof.
move=> p args views x rho P.
exact: coded_safe P.
Qed.

Theorem codeK : blocks code = K.
Proof.
apply: funext=> p.
apply: funext=> args.
apply: funext=> views.
apply: functional_extensionality_dep=> x.
apply: functional_extensionality_dep=> y.
apply: funext=> v.
exact: coded_eq.
Qed.

End Coding.

Section SelfPresentation.
Variable K : Family.
Hypothesis V : Valid K.

Definition encode : Replies := code K V.

Theorem encode_safe : SafeEnv encode.
Proof.
exact: code_safe.
Qed.

Theorem encodeK : blocks encode = K.
Proof.
apply: codeK.
exact: (@covers K V).
Qed.

End SelfPresentation.

Theorem present K : Valid K -> exists R, SafeEnv R /\ blocks R = K.
Proof.
move=> V.
exists (encode V).
exact: conj (encode_safe V) (encodeK V).
Qed.

End CQPresent.

(**md
## Continuity in the completely positive order

On each finite-dimensional space the Choi norm is equivalent to the
ambient norm. Monotonicity therefore bounds all stage sums by one constant
times the summable upper family. The limit commutes with summation over
any choice type of labels.
*)
Module CQCvg.
Import CQState CQRecursion CQKernels CQPresent.

Lemma from_cvg (U V : chsType) (f : nat -> 'SO(U, V)) g :
  (forall n, f n \is cpmap) ->
  (forall n m, (n <= m)%N -> f n ⊑ f m) ->
  (f @ \oo --> g)%classic -> IncreasingLimit f g.
Proof.
move=> P M H.
have E := cvg_lim (@norm_hausdorff _ _) H.
have C : cvgn f by apply/cvg_ex; exists g.
have B n : f n ⊑ g.
  rewrite -E.
  exact (nondecreasing_cvgn_lev M C n).
constructor; [exact: P | exact: M | exact: B | exact: H | exact: E | move=> T].
split.
- move=> L n.
  exact: le_trans (B n) L.
- move=> L.
  rewrite -E.
  exact: lim_lev C L.
Qed.

Lemma constant (U V : chsType) (F : 'SO(U, V)) :
  F \is cpmap -> IncreasingLimit (fun _ => F) F.
Proof.
move=> P.
apply: from_cvg.
- exact: (fun _ => P).
- move=> n m H.
  exact: lexx.
- exact: cvg_cst.
Qed.

Lemma comp_limit (U V W : chsType) (F : nat -> 'SO(V, W)) (G : nat -> 'SO(U, V)) A B :
  IncreasingLimit F A -> IncreasingLimit G B ->
  IncreasingLimit (fun n => F n :o G n) (A :o B).
Proof.
move=> H K.
apply: from_cvg.
- move=> n.
  rewrite cpmapE.
  apply: cqstate.comp_so_ge0; rewrite geso0_cpE.
  + exact: stage_cp H n.
  + exact: stage_cp K n.
- move=> n m L.
  apply: cqstate.leso_comp; [| |exact: stage_mono H n m L |exact: stage_mono K n m L].
  + rewrite geso0_cpE.
    exact: stage_cp H n.
  + rewrite geso0_cpE.
    exact: stage_cp K n.
- exact: so_comp_cvg (stage_cvg H) (stage_cvg K).
Qed.

Section Sum.
Variables (U V : chsType) (I : choiceType) (F : nat -> I -> 'SO(U, V)) (G : I -> 'SO(U, V)).
Hypothesis chain : forall i, IncreasingLimit (fun n => F n i) (G i).
Hypothesis total : summable G.

Lemma stages n : summable (F n).
Proof.
have [a A L] := normv_lbounded (VNorm.clone _ _ (@choinorm U V) _).
have [b B H] := normv_ubounded (VNorm.clone _ _ (@choinorm U V) _).
move: total=> /summableW [M T].
apply: psum_ubounded_summable.
exists (b * M / a)=> J.
rewrite ler_pdivlMr // mulrC.
apply: (le_trans (y := b * psum (normf G) J)); last by rewrite (ler_pM2l B); apply: T.
rewrite /psum !mulr_sumr.
apply: ler_sum=> i _.
apply: (le_trans (L _)).
apply: (le_trans _ (H _)).
apply: choinorm_ge0_le; last exact: stage_upper (chain (val i)) n.
rewrite geso0_cpE.
exact: stage_cp (chain (val i)) n.
Qed.

Lemma sum_limit : IncreasingLimit (fun n => sum (F n)) (sum G).
Proof.
apply: from_cvg.
- move=> n.
  apply: (Kernels.sum_cp (stages n))=> i.
  exact: stage_cp (chain i) n.
- move=> n m H.
  apply: (Kernels.sum_order (stages n) (stages m))=> i.
  exact: stage_mono (chain i) n m H.
- pose s n := Summable.build (stages n).
  have C : cvgn s.
    apply: (snondecreasing_is_cvgn (@choinorm_ge0_add _ _) (b := Summable.build total)).
    + move=> n m H.
      apply/lesP=> i.
      exact: stage_mono (chain i) n m H.
    + move=> n.
      apply/lesP=> i.
      exact: stage_upper (chain i) n.
  have E : limn s = Summable.build total.
    apply/summableP=> i.
    rewrite -summableE_lim //.
    exact: stage_limit (chain i).
  have D : (s @ \oo --> Summable.build total)%classic by rewrite -E.
  exact: summable_sum_cvg D.
Qed.

End Sum.
End CQCvg.

Module CQUniform.
Import CQState CQProcedures CQRecursion CQKernels CQSafe CQPresent.

Definition Along input (b : nat -> ReturnBranch input) (c : ReturnBranch input) :=
  ((forall n, b n = None) /\ c = None) \/
  exists (y : Metadata) (v : Value) (f : nat -> 'CP(Space input, Space y))
    (g : 'CP(Space input, Space y)),
    (forall n, b n = Some (existT _ y (f n), v)) /\
    c = Some (existT _ y g, v) /\
    IncreasingLimit (fun n => f n) g.

Arguments Along {input} b c.

Section Chains.
Variables (F : nat -> Family) (G : Family).
Hypotheses (D : forall n, Valid (F n)) (V : Valid G).
Hypothesis C : forall p args views x y v,
  IncreasingLimit (fun n => F n p args views x y v) (G p args views x y v).

Lemma upper_covers n p args views x y v :
  F n p args views x y v <> 0 -> G p args views x y v <> 0.
Proof.
move=> N Z.
apply: N.
apply: le_anti.
apply/andP; split.
- rewrite -Z.
  exact: stage_upper (C p args views x y v) n.
- rewrite geso0_cpE.
  exact: stage_cp (C p args views x y v) n.
Qed.

Definition approximation n := code G (D n).

Lemma approximationK n : blocks (approximation n) = F n.
Proof.
apply: codeK=> p args views x y v H.
exact: (@covers G V p args views x y v (@upper_covers n p args views x y v H)).
Qed.

Lemma shared p args views x r :
  Along (fun n => approximation n p args views x r) (encode V p args views x r).
Proof.
rewrite /approximation /encode /code.
case: select=> [i|]; last by left.
right.
exists (fst (key i)), (snd (key i)).
exists (fun n => CPMap_Build (proj1 (D n) p args views x (fst (key i)) (snd (key i)))).
exists (CPMap_Build (proj1 V p args views x (fst (key i)) (snd (key i)))).
split; first by move=> n.
split; first reflexivity.
exact: C.
Qed.

Theorem EncodeAlong :
  exists (R : nat -> Replies) (S : Replies),
    (forall n, SafeEnv (R n)) /\ SafeEnv S /\
    (forall n, blocks (R n) = F n) /\ blocks S = G /\
    forall p args views x r, Along (fun n => R n p args views x r) (S p args views x r).
Proof.
exists approximation, (encode V).
split; first by move=> n; exact: code_safe.
split; first exact: encode_safe.
split; first exact: approximationK.
split; [exact: encodeK | exact: shared].
Qed.

End Chains.

Section Limits.
Variables (F : nat -> Family) (G : Family).
Hypothesis D : forall n, Valid (F n).
Hypothesis C : forall p args views x y v,
  IncreasingLimit (fun n => F n p args views x y v) (G p args views x y v).

Lemma limit_positive : Positive G.
Proof.
move=> p args views x y v.
rewrite cpmapE.
apply: (le_trans _ (stage_upper (C p args views x y v) 0%N)).
rewrite geso0_cpE.
exact: stage_cp (C p args views x y v) 0%N.
Qed.

Lemma countable_union : Supported G.
Proof.
move=> p args views x.
exists (fun n => match @choice.unpickle (Countable.clone (nat * nat)%type _) n with
  | Some (k, i) => enumeration (F k) p args views x i
  | None => None end).
move=> y v nonzero.
apply: NNPP=> absent.
apply: nonzero.
apply: le_anti.
apply/andP; split; last by rewrite geso0_cpE limit_positive.
apply: (proj2 (stage_lub (C p args views x y v) 0))=> k.
have E : F k p args views x y v = 0.
  apply: NNPP=> N.
  apply: absent.
  have H : forall y v, F k p args views x y v <> 0 ->
    exists i, enumeration (F k) p args views x i = Some (y, v).
    exact: epsilon_spec _ _ (proj2 (proj2 (D k)) p args views x).
  have [i H0] := H y v N.
  exists (choice.pickle (k, i)).
  by rewrite choice.pickleK.
by rewrite E.
Qed.

Lemma limit_bounded : Bounded G.
Proof.
move=> p args views x rho xs P U.
pose mass_at (K : Family) ys := return_mass (fun y v => K p args views x y v rho) ys.
have H : ((fun n => mass_at (F n) xs) @ \oo --> mass_at G xs)%classic.
  clear U.
  elim: xs=> [|[y v] xs IH]; first exact: cvg_cst.
  have L : linear (fun E : 'SO(Space x, Space y) => \Tr (E rho)).
    by move=> a E T; rewrite !soE linearP.
  exact: cvgD (linear_cvgP L (stage_cvg (C p args views x y v))) IH.
change (mass_at G xs <= \Tr rho).
rewrite -(cvg_lim (@norm_hausdorff _ _) H).
apply: etlim_le.
- apply/cvg_ex.
  by exists (mass_at G xs).
- move=> n.
  exact: (proj1 (proj2 (D n)) p args views x rho xs P U).
Qed.

Theorem valid_limit : Valid G.
Proof.
split; first exact: limit_positive.
split; [exact: limit_bounded | exact: countable_union].
Qed.

End Limits.

Section Supremum.
Variable F : nat -> Family.
Hypothesis D : forall n, Valid (F n).
Hypothesis M : forall n m, (n <= m)%N -> forall p args views x y v,
  F n p args views x y v ⊑ F m p args views x y v.

Definition sup : Family := fun p args views x y v =>
  limn (fun n => F n p args views x y v).

Lemma operation n p args views x y v : F n p args views x y v \is cptn.
Proof.
apply/(cp_isqoP (CPMap_Build (proj1 (D n) p args views x y v)))=> rho P.
have B := proj1 (proj2 (D n)) p args views x rho [(y, v)] P
  (NoDup_cons _ (fun h : In (y, v) [] => h) (NoDup_nil _)).
by rewrite /return_mass /= addr0 in B.
Qed.

Theorem sup_limit p args views x y v :
  IncreasingLimit (fun n => F n p args views x y v) (sup p args views x y v).
Proof.
apply: CQCvg.from_cvg.
- move=> n.
  exact: (proj1 (D n) p args views x y v).
- move=> n m H.
  exact: (@M n m H p args views x y v).
- apply: (@QOCPO.chainqo_cvg _ _
    (fun n => QOperation_Build (operation n p args views x y v))).
  move=> n.
  exact: (@M n n.+1 (leqnSn n) p args views x y v).
Qed.

Theorem sup_valid : Valid sup.
Proof.
exact: valid_limit D sup_limit.
Qed.

End Supremum.
End CQUniform.

(* Group two path families by the same pairs of output index and result.
   Comparing the groups permits different enumerations and different
   decompositions into CP maps in the two implementations. *)
Module NativeOrder.
Import CQState CQAggregation CQExecution CQDenotation CQProcedures CQRecursion CQSafe.

Definition output x y v (b : ReturnBranch x) : 'SO(Space x, Space y) :=
  if b is Some a then result_at y v a else 0.

Definition result x (A : Route -> ReturnBranch x) y v :=
  sum (fun r => output y v (A r)).

Definition label x (b : ReturnBranch x) :=
  if b is Some (existT m _, v) then Some (m, v) else None.

Definition test y := forall m : Metadata, Value -> 'SO(Space m, Space y).

Definition score x y (K : test y) (b : ReturnBranch x) : 'SO(Space x, Space y) :=
  if b is Some (existT m E, v) then K m v :o E else 0.

Definition labels x (A B : Route -> ReturnBranch x) r :=
  match r with
  | Nested a => label (A a)
  | ThenDo b Atomic => label (B b)
  | _ => None
  end.

Section Group.
Variable names : Route -> option (Metadata * Value).

Definition slot x (b : ReturnBranch x) :=
  if label b is Some a then CQKernels.choose names a else Atomic.

Definition at_slot r := if CQKernels.keep names r then names r else None.

Lemma slotK a : (exists t, names t = Some a) ->
  at_slot (CQKernels.choose names a) = Some a.
Proof.
move=> H.
have E : names (CQKernels.choose names a) = Some a := epsilon_spec _ _ H.
by rewrite /at_slot /CQKernels.keep E eqxx.
Qed.

Lemma slot_valid r a : at_slot r = Some a -> CQKernels.choose names a = r.
Proof.
rewrite /at_slot /CQKernels.keep.
case E: (names r)=> [b|] //.
by case: eqP=> // H [ <-].
Qed.

Lemma one_group x y (K : test y) (b : ReturnBranch x) r :
  (forall a, label b = Some a -> exists t, names t = Some a) ->
  cqstate.sunit_def (slot b) (score K b) r =
  match at_slot r with
  | Some (m, v) => K m v :o output m v b
  | None => 0
  end.
Proof.
case: b=> [[[m E] v]|] H.
- have G := slotK (H (m, v) erefl).
  rewrite /cqstate.sunit_def /slot /label /score /=.
  case: eqP=> [eq|neq].
  + rewrite eq G /output /result_at.
    cbn [fst snd].
    rewrite CQComposition.channel_at_self.
    by case: excluded_middle_informative.
  + case R: (at_slot r)=> [[n w]|] //.
    rewrite /output /result_at.
    cbn [fst snd].
    destruct (excluded_middle_informative (v = w)) as [vw|vw]; last by rewrite comp_so0r.
    subst w.
    have D : m <> n.
      move=> mn; subst n.
      apply: neq.
      symmetry; exact: slot_valid R.
    by rewrite (CQComposition.channel_at_different E D) comp_so0r.
- rewrite /cqstate.sunit_def /score /output.
  by case: eqP; case: at_slot=> [[m v]|] //; rewrite comp_so0r.
Qed.

Lemma grouped x y (A : Route -> ReturnBranch x) (K : test y)
    (S : summable (fun t => score K (A t))) r :
  (forall t a, label (A t) = Some a -> exists u, names u = Some a) ->
  (forall m v, summable (fun t => output m v (A t))) ->
  cqstate.sdlet_def (fun t => slot (A t)) (Summable.build S) r =
  match at_slot r with
  | Some (m, v) => K m v :o result A m v
  | None => 0
  end.
Proof.
move=> H T; rewrite /cqstate.sdlet_def.
transitivity (sum (fun t => match at_slot r with
  | Some (m, v) => K m v :o output m v (A t)
  | None => 0
  end)).
- apply: cqstate.eq_sum=> t.
  exact: one_group (H t).
- case: at_slot=> [[m v]|]; last exact: summable_sum_cst0.
  exact: CQComposition.sum_precompose (T m v).
Qed.

End Group.

Lemma output_cp x m v (b : ReturnBranch x) : output m v b \is cpmap.
Proof.
case: b=> [a|]; [exact: result_at_cp | exact: is_cpmap].
Qed.

Theorem score_order x y (A B : Route -> ReturnBranch x) (K L : test y) :
  (forall m v, summable (fun t => output m v (A t))) ->
  (forall m v, summable (fun t => output m v (B t))) ->
  summable (fun t => score K (A t)) -> summable (fun t => score L (B t)) ->
  (forall m v, result A m v ⊑ result B m v) ->
  (forall m v, K m v \is cpmap) -> (forall m v, K m v ⊑ L m v) ->
  sum (fun t => score K (A t)) ⊑ sum (fun t => score L (B t)).
Proof.
move=> U V S T H C D.
pose f := labels A B.
have HA t a (E : label (A t) = Some a) : exists u, f u = Some a by exists (Nested t).
have HB t a (E : label (B t) = Some a) : exists u, f u = Some a by exists (ThenDo t Atomic).
rewrite -(cqstate.sdlet_sum (fun t => slot f (A t)) (Summable.build S)).
rewrite -(cqstate.sdlet_sum (fun t => slot f (B t)) (Summable.build T)).
apply: Kernels.sum_order; [exact: sdlet_summable_subproof |exact: sdlet_summable_subproof |].
move=> r; rewrite (grouped S r HA U) (grouped T r HB V).
case: at_slot=> [[m v]|]; last exact: lexx.
apply: cqstate.leso_comp; [| |exact: D |exact: H].
- by rewrite geso0_cpE; exact: C.
- rewrite geso0_cpE; apply: Kernels.sum_cp; first exact: U.
  by move=> t; exact: output_cp.
Qed.

Definition block (A : Instrument) : Kernel :=
  fun x y => aggregate_channel (A x) y.

Definition refines (A B : Instrument) := forall x y, block A x y ⊑ block B x y.

Lemma summable_at (A : Instrument) x y : Safe A ->
  summable (fun r => CQComposition.entry y (A x r)).
Proof.
move=> H; apply: channel_family_summable.
apply: H; exact: is_psdlf.
Qed.

Lemma block_cp (A : Instrument) x y : Safe A -> block A x y \is cpmap.
Proof.
move=> H; apply: aggregate_channel_positive; exact: summable_at H.
Qed.

Definition tag x (b : Branch x) := option_map (fun op => (op, Box tt)) b.

Lemma tagE x m v (b : Branch x) :
  output m v (tag b) =
  if excluded_middle_informative (Box tt = v) then CQComposition.entry m b else 0.
Proof.
by case: b=> [a|]; rewrite /output /tag /CQComposition.entry /= /result_at /=;
  case: (excluded_middle_informative (Box tt = v)).
Qed.

Definition apply_test x y (K : forall m, 'SO(Space m, Space y)) (b : Branch x) :=
  if b is Some (existT m E) then K m :o E else 0.

Lemma continuation_order x y (A B : Instrument) (K L : forall m, 'SO(Space m, Space y)) :
  Safe A -> Safe B -> refines A B ->
  summable (fun t => apply_test K (A x t)) -> summable (fun t => apply_test L (B x t)) ->
  (forall m, K m \is cpmap) -> (forall m, K m ⊑ L m) ->
  sum (fun t => apply_test K (A x t)) ⊑ sum (fun t => apply_test L (B x t)).
Proof.
move=> U V H S T C D.
have liftE (F : forall m, 'SO(Space m, Space y)) (P : Instrument) :
  (fun t => apply_test F (P x t)) =
  (fun t => score (fun m _ => F m) (tag (P x t))).
  by apply: funext=> t; case: (P x t)=> [[m E]|].
have tagF (P : Instrument) m v :
  (fun t => output m v (tag (P x t))) =
  if excluded_middle_informative (Box tt = v)
  then (fun t => CQComposition.entry m (P x t)) else (fun _ => 0).
  apply: funext=> t; rewrite tagE.
  by case: excluded_middle_informative.
rewrite (liftE K A) in S *.
rewrite (liftE L B) in T *.
apply: score_order; [| |exact: S |exact: T | | |].
- move=> m v; rewrite tagF; destruct (excluded_middle_informative (Box tt = v)).
  + exact: summable_at U.
  + exact: summable_zero_subproof.
- move=> m v; rewrite tagF; destruct (excluded_middle_informative (Box tt = v)).
  + exact: summable_at V.
  + exact: summable_zero_subproof.
- move=> m v; rewrite /result !tagF; destruct (excluded_middle_informative (Box tt = v)).
  + exact: H.
  + exact: lexx.
- by move=> m v; exact: C.
- by move=> m v; exact: D.
Qed.

Lemma sequenceE A B x y : Safe A -> Safe B ->
  block (sequence A B) x y =
    sum (fun t => apply_test (fun m => block B m y) (A x t)).
Proof.
move=> U V.
apply: (@CQComposition.route_kernel_sequence_from_sum x (A x) B y).
- exact: summable_at (sequence_safe U V).
- by move=> m; exact: summable_at V.
Qed.

Lemma sequence_summable A B x y : Safe A -> Safe B ->
  summable (fun t => apply_test (fun m => block B m y) (A x t)).
Proof.
move=> U V.
apply: (@CQComposition.post_summable _ _ x y (A x) B).
- apply: CQComposition.sequence_pair_summable.
  exact: summable_at (sequence_safe U V).
- by move=> m; exact: summable_at V.
Qed.

Lemma sequence_mono A B F G :
  Safe A -> Safe B -> Safe F -> Safe G ->
  refines A B -> refines F G -> refines (sequence A F) (sequence B G).
Proof.
move=> U V W Z H D x y.
rewrite (sequenceE x y U W) (sequenceE x y V Z).
apply: continuation_order; [exact: U |exact: V |exact: H | | | |].
- exact: sequence_summable U W.
- exact: sequence_summable V Z.
- by move=> m; exact: block_cp W.
- by move=> m; exact: D.
Qed.

Lemma closeE x y (b : Branch x) :
  CQComposition.entry y (follow b (exit x)) =
    apply_test (fun m => CQComposition.entry y (exit x m)) b.
Proof.
exact: CQComposition.follow_entry.
Qed.

Lemma entry_cp x y (b : Branch x) : CQComposition.entry y b \is cpmap.
Proof.
case: b=> [op|]; [exact: channel_at_cp |exact: is_cpmap].
Qed.

Lemma scoped_mono A B :
  Safe A -> Safe B -> refines A B -> refines (scoped A) (scoped B).
Proof.
move=> U V H x y.
have eq (F : Instrument) :
  (fun r => CQComposition.entry y (scoped F x r)) =
  (fun r => apply_test (fun m => CQComposition.entry y (exit x m)) (F x r)).
  apply: funext=> r; exact: closeE.
change (sum (fun r => CQComposition.entry y (scoped A x r)) ⊑
  sum (fun r => CQComposition.entry y (scoped B x r))).
rewrite !eq.
apply: continuation_order; [exact: U |exact: V |exact: H | | | |].
- rewrite -eq; exact: summable_at (scoped_safe U).
- rewrite -eq; exact: summable_at (scoped_safe V).
- by move=> m; exact: entry_cp.
- by move=> m; exact: lexx.
Qed.

Lemma nested_sum (A : Instrument) x y :
  Safe A -> (forall r, as_nested r = None -> A x r = None) ->
  summable (fun r => CQComposition.entry y (A x (Nested r))) /\
  block A x y = sum (fun r => CQComposition.entry y (A x (Nested r))).
Proof.
move=> U E.
have M : pcancel Nested as_nested by [].
have N : ocancel as_nested Nested by case.
have Z r (H : as_nested r = None) : CQComposition.entry y (A x r) = 0 by rewrite E.
have S := proj2 (cqstate.reindex_summableP M N Z) (summable_at x y U).
split; first exact: S.
apply: (cqstate.sum_reindex M N); [exact: Z | exact: S].
Qed.

Lemma scopeE A x y : Safe A -> block (scope A) x y = block (scoped A) x y.
Proof.
move=> H.
have Z r : as_nested r = None -> scope A x r = None by case: r.
exact: (proj2 (nested_sum y (scope_safe H) Z)).
Qed.

Lemma scope_mono A B : Safe A -> Safe B -> refines A B ->
  refines (scope A) (scope B).
Proof.
move=> U V H x y.
rewrite (scopeE x y U) (scopeE x y V).
exact: scoped_mono U V H x y.
Qed.

Lemma conditionalE o e A B x :
  conditional o e A B x =
    match typed_value bool o (build_state x 0) e with
    | Some b => scope (if b then A else B) x
    | None => empty x
    end.
Proof.
apply: funext=> r; rewrite /conditional.
by case: r; case: typed_value=> [[|]|].
Qed.

Lemma conditional_mono o e A B F G :
  Safe A -> Safe B -> Safe F -> Safe G ->
  refines A B -> refines F G -> refines (conditional o e A F) (conditional o e B G).
Proof.
move=> U V W Z H D x y.
rewrite /block !conditionalE.
case: typed_value=> [[|]|]; last exact: lexx.
- exact: scope_mono U V H x y.
- exact: scope_mono W Z D x y.
Qed.

Lemma stepE o e A B x :
  loop_step o e A B x =
    match typed_value bool o (build_state x 0) e with
    | Some true => sequence (scoped A) B x
    | Some false => deterministic skip x
    | None => empty x
    end.
Proof.
apply: funext=> r; rewrite /loop_step.
by case: r; case: typed_value=> [[|]|].
Qed.

Lemma iter_mono o e A B n : Safe A -> Safe B -> refines A B ->
  refines (loop_iter n o e A) (loop_iter n o e B).
Proof.
move=> U V H.
elim: n=> [|n IH] x y; first exact: lexx.
rewrite /block /= !stepE.
case: typed_value=> [[|]|]; try exact: lexx.
exact: (sequence_mono (scoped_safe U) (scoped_safe V)
  (loop_iter_safe n o e U) (loop_iter_safe n o e V) (scoped_mono U V H) IH x y).
Qed.

Lemma loop_limit o e A x y : Safe A ->
  IncreasingLimit (fun n => block (loop_iter n o e A) x y)
    (block (fun m r => loop o e A r m) x y).
Proof.
move=> U.
pose f r := CQComposition.entry y (loop o e A r x).
have E : (fun n => block (loop_iter n o e A) x y) = CQLimits.bounded CQWhile.depth f.
  apply: funext=> n; apply: cqstate.eq_sum=> r.
  rewrite CQWhile.loop_cutoff /CQLimits.filtered /f.
  by case: leq.
rewrite E; apply: series_limit.
- exact: summable_at (loop_safe o e U).
- by move=> r; exact: entry_cp.
Qed.

Lemma loop_mono o e A B : Safe A -> Safe B -> refines A B ->
  refines (fun m r => loop o e A r m) (fun m r => loop o e B r m).
Proof.
move=> U V H x y.
apply/(stage_lub (loop_limit o e x y U))=> n.
apply: le_trans (stage_upper (loop_limit o e x y V) n).
exact: iter_mono U V H x y.
Qed.

Definition at_proc (R S : Replies) p := forall args views x y v,
  result (R p args views x) y v ⊑ result (S p args views x) y v.

Definition write_test o dst y : test y :=
  fun m v => CQComposition.entry y (classical (write_value o dst v) m).

Lemma dispatchE R o dst p es rs x y : SafeEnv R ->
  let row := dispatch R o dst p es rs in
  summable (fun r => CQComposition.entry y (row x (Nested r))) /\
  block row x y = sum (fun r => CQComposition.entry y (row x (Nested r))).
Proof.
move=> H; apply: nested_sum; first exact: dispatch_safe H.
by case.
Qed.

Lemma writeE R o dst p es rs x y args views :
  values_of o (build_state x 0) es = Some args ->
  checked_registers (meta_references x) rs = Some views ->
  (fun r => CQComposition.entry y (dispatch R o dst p es rs x (Nested r))) =
  (fun r => score (write_test o dst y) (R p args views x r)).
Proof.
move=> H D; apply: funext=> r; rewrite /dispatch H /= D /=.
case: (R p args views x r)=> [[[m E] v]|]; last by [].
exact: (@CQComposition.follow_entry x y (Some (existT _ m E))
  (classical (write_value o dst v))).
Qed.

Definition below (R S : Replies) := forall p, at_proc R S p.

Lemma dispatch_mono R S o dst p es rs : SafeEnv R -> SafeEnv S -> at_proc R S p ->
  refines (dispatch R o dst p es rs) (dispatch S o dst p es rs).
Proof.
move=> U V H x y.
have [A ->] := dispatchE o dst p es rs x y U.
have [B ->] := dispatchE o dst p es rs x y V.
case E: (values_of o (build_state x 0) es)=> [args|].
- case F: (checked_registers (meta_references x) rs)=> [views|].
  + rewrite (writeE R dst p y E F) in A *.
    rewrite (writeE S dst p y E F) in B *.
    apply: score_order; [| |exact: A |exact: B |exact: H | |].
    * move=> m v; apply: return_summable; apply: U; exact: is_psdlf.
    * move=> m v; apply: return_summable; apply: V; exact: is_psdlf.
    * by move=> m v; exact: entry_cp.
    * by move=> m v; exact: lexx.
  + by rewrite /dispatch E /= F; exact: lexx.
- by rewrite /dispatch E; exact: lexx.
Qed.

Theorem local_mono R S o c : SafeEnv R -> SafeEnv S ->
  (forall p, List.In p (calls c) -> at_proc R S p) ->
  refines (run R o c) (run S o c).
Proof.
move=> U V; induction c; cbn [run calls]; move=> H; try by move=> x y; exact: lexx.
- apply: (sequence_mono (run_safe _ _ U) (run_safe _ _ V)
    (run_safe _ _ U) (run_safe _ _ V)).
  + apply: IHc1=> p h; apply: H; apply: in_or_app; by left.
  + apply: IHc2=> p h; apply: H; apply: in_or_app; by right.
- exact: scope_mono (run_safe _ _ U) (run_safe _ _ V) (IHc H).
- apply: (conditional_mono _ _ (run_safe _ _ U) (run_safe _ _ V)
    (run_safe _ _ U) (run_safe _ _ V)).
  + apply: IHc1=> p h; apply: H; apply: in_or_app; by left.
  + apply: IHc2=> p h; apply: H; apply: in_or_app; by right.
- exact: loop_mono (run_safe _ _ U) (run_safe _ _ V) (IHc H).
- apply: dispatch_mono; [exact: U |exact: V |apply: H; by left].
Qed.

Theorem run_mono R S o c : SafeEnv R -> SafeEnv S -> below R S ->
  refines (run R o c) (run S o c).
Proof.
move=> U V H; apply: local_mono U V _.
by move=> p _; exact: H.
Qed.

Lemma follow_output x y v (a : Branch x) F :
  output y v (follow_return a F) =
  apply_test (fun m => output y v (F m)) a.
Proof.
case: a=> [[m E]|] //.
rewrite /follow_return /apply_test.
case: (F m)=> [[[n G] w]|]; last by rewrite /output comp_so0l.
rewrite /output /result_at.
cbn [fst snd].
destruct (excluded_middle_informative (w = v)); last by rewrite comp_so0l.
rewrite /channel_at.
case: excluded_middle_informative=> [eq|_]; first by subst y.
by rewrite comp_so0l.
Qed.

Definition leave p x (A : Instrument) m r :=
  follow_return (A m r) (finish_proc p x).

Lemma leave_sum p x A m y v : Safe A ->
  summable (fun r => output y v (leave p x A m r)).
Proof.
move=> H; apply: return_summable.
pose rho := \1 : 'End(Space m).
pose s := build_state x 0.
have E : (fun r => option_map fst (apply_return rho (leave p x A m r))) =
  (fun r => bind (apply_branch rho (A m r)) (fun u => option_map fst (finish p s u))).
  apply: funext=> r; rewrite /leave.
  rewrite (@follow_return_simulation m rho _ _ (finish p s)
    (fun n sigma => @finish_proc_action p x n sigma 0)).
  by case: apply_branch.
rewrite E.
apply: (@map_family CQMass.countable_mass_laws _ _ _ _ (H m rho (is_psdlf _))).
exact: finish_mass.
Qed.

Lemma leave_mono p x A B : Safe A -> Safe B -> refines A B ->
  forall m y v, result (leave p x A m) y v ⊑ result (leave p x B m) y v.
Proof.
move=> U V H m y v.
have E (F : Instrument) :
  (fun r => output y v (leave p x F m r)) =
  (fun r => apply_test (fun n => output y v (finish_proc p x n)) (F m r)).
  apply: funext=> r; exact: follow_output.
rewrite /result !E.
apply: continuation_order; [exact: U |exact: V |exact: H | | | |].
- rewrite -E; exact: leave_sum U.
- rewrite -E; exact: leave_sum V.
- by move=> n; exact: output_cp.
- by move=> n; exact: lexx.
Qed.

Lemma invokeE P p args views x y v : Safe (P p) ->
  result (invoke P p args views x) y v =
  apply_test (fun m => result (leave p x (P p) m) y v) (entry p args views x).
Proof.
move=> U; rewrite /result /invoke.
case: entry=> [[m E]|]; last exact: summable_sum_cst0.
transitivity (sum (fun r => output y v (leave p x (P p) m r) :o E)).
- by apply: cqstate.eq_sum=> r; exact: follow_output.
- exact: CQComposition.sum_postcompose (leave_sum _ _ _ _ _ U).
Qed.

Theorem lift_mono R S : SafeEnv R -> SafeEnv S -> below R S -> below (lift R) (lift S).
Proof.
move=> U V H p args views x y v.
rewrite /lift (@invokeE (fun q => run R (owner_name q) (proc_body q)) p args views x y v
  (run_safe _ _ U))
  (@invokeE (fun q => run S (owner_name q) (proc_body q)) p args views x y v (run_safe _ _ V)).
case: entry=> [[m E]|]; last exact: lexx.
apply: cqstate.leso_comp; [| | |exact: lexx].
- rewrite geso0_cpE.
  apply: Kernels.sum_cp; first exact: leave_sum (run_safe _ _ U).
  by move=> r; exact: output_cp.
- by rewrite geso0_cpE; exact: is_cpmap.
- exact: leave_mono (run_safe _ _ U) (run_safe _ _ V) (run_mono _ _ U V H) m y v.
Qed.

End NativeOrder.

(* Native environments are actual families of superoperators. Choosing
   representatives computes their interpretation. The two step theorems
   show that every safe presentation gives the same interpretation. *)
Module NativeSemantics.
Import CQState CQDenotation CQProcedures CQSafe CQPresent NativeOrder.

Record Environment := Pack {
  operator : Family;
  valid : Valid operator
}.

Definition project (R : Replies) (H : SafeEnv R) := Pack (blocks_valid H).

Definition routes (P : Environment) := encode (valid P).

Definition D P o c := block (run (routes P) o c).

Definition Phi (P : Environment) := project (lift_safe (encode_safe (valid P))).

Definition leq (P Q : Environment) :=
  forall p args views x y v, operator P p args views x y v ⊑ operator Q p args views x y v.

Lemma routesK P : blocks (routes P) = operator P.
Proof.
exact: encodeK.
Qed.

Lemma ext P Q : operator P = operator Q -> P = Q.
Proof.
case: P Q=> [A U] [B V] /= H.
subst B.
by rewrite (proof_irrelevance _ U V).
Qed.

Lemma antisym P Q : leq P Q -> leq Q P -> P = Q.
Proof.
move=> U V; apply: ext.
apply: funext=> p; apply: funext=> args; apply: funext=> views.
apply: functional_extensionality_dep=> x; apply: functional_extensionality_dep=> y.
by apply: funext=> v; apply: le_anti; apply/andP; split; [exact: U |exact: V].
Qed.

Lemma route_order P Q : leq P Q -> below (routes P) (routes Q).
Proof.
move=> H p args views x y v.
change (blocks (routes P) p args views x y v ⊑ blocks (routes Q) p args views x y v).
rewrite !routesK; exact: H.
Qed.

Theorem D_mono P Q o c : leq P Q -> CQWhile.below (D P o c) (D Q o c).
Proof.
move=> H.
exact: run_mono (encode_safe (valid P)) (encode_safe (valid Q)) (route_order H).
Qed.

Theorem Phi_mono P Q : leq P Q -> leq (Phi P) (Phi Q).
Proof.
move=> H.
exact: lift_mono (encode_safe (valid P)) (encode_safe (valid Q)) (route_order H).
Qed.

Lemma congruent R S : blocks R = blocks S -> below R S.
Proof.
move=> H p args views x y v.
change (blocks R p args views x y v ⊑ blocks S p args views x y v).
by rewrite H; exact: lexx.
Qed.

Theorem command_step R (U : SafeEnv R) o c :
  D (project U) o c = block (run R o c).
Proof.
pose P := project U.
have E : blocks (routes P) = blocks R := routesK P.
apply: functional_extensionality_dep=> x; apply: functional_extensionality_dep=> y.
apply: le_anti; apply/andP; split.
- exact: run_mono o c (encode_safe (valid P)) U (congruent E) x y.
- exact: run_mono o c U (encode_safe (valid P)) (congruent (esym E)) x y.
Qed.

Theorem procedure_step R (U : SafeEnv R) :
  Phi (project U) = project (lift_safe U).
Proof.
pose P := project U.
have E : blocks (routes P) = blocks R := routesK P.
apply: antisym.
- exact: lift_mono (encode_safe (valid P)) U (congruent E).
- exact: lift_mono U (encode_safe (valid P)) (congruent (esym E)).
Qed.

Theorem command_commutes P (H : SafeEnv (CQRecursion.invoke P)) o c :
  D (project H) o c = block (CQRecursion.interpret P o c).
Proof.
by rewrite command_step run_invoke.
Qed.

Theorem Phi_commutes P (H : SafeEnv (CQRecursion.invoke P)) :
  Phi (project H) = project (phi_safe H).
Proof.
rewrite procedure_step; apply: ext.
change (blocks (lift (CQRecursion.invoke P)) = blocks (CQRecursion.invoke (CQRecursion.Phi P))).
by rewrite lift_invoke.
Qed.

Definition zero := project empty_replies_safe.

Definition solution := project solution_safe.

Fixpoint iterate n := if n is S k then Phi (iterate k) else zero.

Lemma bottom P : leq zero P.
Proof.
move=> p args views x y v.
change (sum (fun _ : Route => (0 : 'SO(Space x, Space y))) ⊑ operator P p args views x y v).
rewrite summable_sum_cst0 geso0_cpE.
exact: (proj1 (valid P)).
Qed.

Lemma iterateE n : iterate n = project (approx_safe n).
Proof.
elim: n=> [|n IH].
- apply: ext.
  change (blocks empty_replies = blocks (CQRecursion.invoke (CQRecursion.approx 0))).
  by rewrite invoke_empty.
- by rewrite /= IH Phi_commutes; apply: ext.
Qed.

Theorem procedure_fixed : Phi solution = solution.
Proof.
rewrite /solution procedure_step; apply: ext.
change (blocks (lift (CQRecursion.invoke CQRecursion.solution)) =
  blocks (CQRecursion.invoke CQRecursion.solution)).
by rewrite lift_solution.
Qed.

Theorem procedure_lub P : leq solution P <-> forall n, leq (iterate n) P.
Proof.
split.
- move=> H n p args views x y v; rewrite iterateE.
  apply: le_trans (H p args views x y v).
  exact: CQRecursion.stage_upper (CQRecursion.procedure_limit p args views x y v) n.
- move=> H p args views x y v.
  apply/(CQRecursion.stage_lub (CQRecursion.procedure_limit p args views x y v))=> n.
  have L := H n.
  rewrite iterateE in L.
  exact: L.
Qed.

Theorem procedure_least P : leq (Phi P) P -> leq solution P.
Proof.
move=> H; apply/procedure_lub=> n.
elim: n=> [|n IH]; first exact: bottom.
move=> p args views x y v.
exact: le_trans (Phi_mono IH p args views x y v) (H p args views x y v).
Qed.

Theorem command_approximant n o c :
  D (iterate n) o c = CQRecursion.command_kernel n o c.
Proof.
by rewrite iterateE command_commutes.
Qed.

Theorem command_denotation o c : D solution o c = denote o c.
Proof.
by rewrite /solution command_commutes CQRecursion.solution_interpret.
Qed.

Theorem procedure_denotation : operator solution = denote_proc.
Proof.
reflexivity.
Qed.

Theorem command_correspondence o c x rho y :
  operational o c x rho y = D solution o c x y rho.
Proof.
rewrite command_denotation; exact: operational_denotational.
Qed.

Theorem procedure_correspondence p args views x rho y v :
  operational_proc p args views x rho y v = operator solution p args views x y v rho.
Proof.
exact: procedure_operational_denotational.
Qed.

Theorem substitution P Q o c :
  (forall p, List.In p (calls c) -> operator P p = operator Q p) -> D P o c = D Q o c.
Proof.
move=> H.
have L R S (E : forall p, List.In p (calls c) -> operator R p = operator S p) :
  CQWhile.below (D R o c) (D S o c).
  move=> i j.
  refine (@local_mono (routes R) (routes S) o c (encode_safe (valid R))
    (encode_safe (valid S)) _ i j).
  move=> p Hp args views x y v.
  change (blocks (routes R) p args views x y v ⊑ blocks (routes S) p args views x y v).
  rewrite !routesK (E p Hp); exact: lexx.
apply: functional_extensionality_dep=> x; apply: functional_extensionality_dep=> y.
apply: le_anti; apply/andP; split; first exact: L H x y.
apply: L=> p h; exact: esym (H p h).
Qed.

(* A countable support is sufficient for composition on native values. *)
Definition support (A : Instrument) x n :=
  if choice.unpickle n is Some r then CQComposition.target (A x r) else None.

Definition compose (I : nat -> option Metadata) (K L : Kernel) x y :=
  sum (fun n => if CQComposition.representative_at I n is Some m
    then L m y :o K x m else 0).

Lemma composed A x y K :
  Safe A -> summable (fun r => CQComposition.post y K (A x r)) ->
  CQComposition.after_first (A x) K y = compose (support A x) (block A) K x y.
Proof.
move=> H S; apply: CQComposition.regroup; last exact: S.
- move=> r m E; exists (choice.pickle r).
  by rewrite /support choice.pickleK.
- by move=> m; exact: summable_at H.
Qed.

Theorem sequence P o a b x y :
  D P o (CSeq a b) x y =
    compose (support (run (routes P) o a) x) (D P o a) (D P o b) x y.
Proof.
have U := run_safe o a (encode_safe (valid P)).
have V := run_safe o b (encode_safe (valid P)).
rewrite /D /= (sequenceE x y U V).
apply: composed; first exact: U.
exact: sequence_summable U V.
Qed.

Theorem close P o a x y :
  D P o (CBlock a) x y =
    compose (support (run (routes P) o a) x) (D P o a)
      (fun m z => CQComposition.entry z (CQExecution.exit x m)) x y.
Proof.
have H := run_safe o a (encode_safe (valid P)).
rewrite /D /= (scopeE x y H).
have E : (fun r => CQComposition.entry y (scoped (run (routes P) o a) x r)) =
  (fun r => CQComposition.post y (fun m z => CQComposition.entry z (CQExecution.exit x m))
    (run (routes P) o a x r)).
  apply: funext=> r; exact: closeE.

transitivity (sum (fun r => CQComposition.entry y (scoped (run (routes P) o a) x r)));
  first by [].
rewrite E; apply: composed; first exact: H.
rewrite -E; exact: summable_at (scoped_safe H).
Qed.

(* Equation (3) groups the outcomes of a single call by caller state and
   return value. The representative labels enumerate each pair once. *)
Definition returns P p args views x r := label (routes P p args views x r).

Theorem call P o dst p es rs x y args views :
  values_of o (build_state x 0) es = Some args ->
  checked_registers (meta_references x) rs = Some views ->
  D P o (CCall dst p es rs) x y =
  sum (fun n => match at_slot (returns P p args views x) n with
    | Some (m, v) => write_test o dst y m v :o operator P p args views x m v
    | None => 0
    end).
Proof.
move=> H T.
have U := encode_safe (valid P).
have [S E] := dispatchE o dst p es rs x y U.
rewrite (writeE _ dst p y H T) in S E.
rewrite /D /= E.
pose f := returns P p args views x.
pose A := routes P p args views x.
rewrite -(cqstate.sdlet_sum (fun r => slot f (A r)) (Summable.build S)).
have B r a (L : label (A r) = Some a) : exists t, f t = Some a by exists r.
have G m v : summable (fun t => output m v (A t)).
  exact: blocks_summable U p args views x m v.
apply: cqstate.eq_sum=> r; rewrite (grouped S r B G).
rewrite /f; case: at_slot=> [[m v]|] //.
have J : result A m v = operator P p args views x m v.
  by change (blocks (routes P) p args views x m v = operator P p args views x m v);
    rewrite routesK.
by rewrite J.
Qed.

Definition prepare P p := run (routes P) (owner_name p) (proc_body p).

Definition finish p x v : Kernel := fun m y => output y v (finish_proc p x m).

Lemma returned P p x m y v :
  result (leave p x (prepare P p) m) y v =
    compose (support (prepare P p) m)
      (D P (owner_name p) (proc_body p)) (finish p x v) m y.
Proof.
have H : Safe (prepare P p) := run_safe _ _ (encode_safe (valid P)).
have E : (fun r => output y v (leave p x (prepare P p) m r)) =
  (fun r => CQComposition.post y (finish p x v) (prepare P p m r)).
  apply: funext=> r; exact: follow_output.
rewrite /result E.
apply: composed; first exact: H.
rewrite -E; exact: leave_sum H.
Qed.

(* Equation (5) for every candidate. The entry map is zero on an
   invalid invocation. A successful invocation uses only the body kernel
   at the chosen entry, then evaluates the return and restores the frame. *)
Theorem unfold P p args views x y v :
  operator (Phi P) p args views x y v =
  apply_test (fun m => compose (support (prepare P p) m)
    (D P (owner_name p) (proc_body p)) (finish p x v) m y)
    (CQExecution.entry p args views x).
Proof.
have U : Safe (prepare P p) := run_safe _ _ (encode_safe (valid P)).
transitivity (result (CQRecursion.invoke (prepare P) p args views x) y v); first by [].
rewrite (@invokeE (prepare P) p args views x y v U).
by case: CQExecution.entry=> [[m E]|] //; rewrite /apply_test returned.
Qed.

End NativeSemantics.

(* Use the support of each limiting row to synchronize all stages.
   A common label lets us take limits along a fixed finite path before
   summing over paths, even for nested loops and recursive calls. *)
Module NativeContinuity.
Import CQState CQExecution CQDenotation CQProcedures CQRecursion CQSafe
  CQPresent NativeOrder NativeSemantics CQCvg CQUniform CQComposition CQAggregation.

Definition coupled x (b : nat -> Branch x) (c : Branch x) :=
  ((forall n, b n = None) /\ c = None) \/
  exists (m : Metadata) (f : nat -> 'CP(Space x, Space m)) (g : 'CP(Space x, Space m)),
    (forall n, b n = Some (existT _ m (f n))) /\
    c = Some (existT _ m g) /\ IncreasingLimit (fun n => f n) g.

Lemma same x (a : Branch x) : coupled (fun _ => a) a.
Proof.
case: a=> [[m E]|]; last by left.
right; exists m, (fun _ => E), E; split; first by [].
split; first by [].
apply: constant; exact: is_cpmap.
Qed.

Lemma continuation x (a : nat -> Branch x) b
    (F : nat -> forall m, Branch m) G :
  coupled a b -> (forall m, coupled (fun n => F n m) (G m)) ->
  coupled (fun n => follow (a n) (F n)) (follow b G).
Proof.
move=> [[A ->]|[m [f [g [A [-> H]]]]]] K.
- left; split=> // n; by rewrite A.
case: (K m)=> [[B D]|[k [u [v [B [D L]]]]]].
- left; split; [move=> n; rewrite A /follow B | rewrite /follow D]; by [].
right; exists k, (fun n => CPMap.clone _ _ (u n :o f n) _), (CPMap.clone _ _ (v :o g) _).
split; first by move=> n; rewrite A /follow B.
split; first by rewrite /follow D.
exact: comp_limit L H.
Qed.

Lemma write o dst x (a : nat -> ReturnBranch x) b : Along a b ->
  coupled (fun n => reply_write o dst x (a n)) (reply_write o dst x b).
Proof.
move=> [[A ->]|[m [v [f [g [A [-> H]]]]]]].
- left; split=> // n; by rewrite A.
have E : a = fun n => Some (existT _ m (f n), v) by apply: funext.
rewrite E /reply_write; apply: continuation; last by move=> k; exact: same.
by right; exists m, f, g.
Qed.

Lemma same_return x (a : ReturnBranch x) : Along (fun _ => a) a.
Proof.
case: a=> [[[m E] v]|]; last by left.
right; exists m, v, (fun _ => E), E; split; first by [].
split; first by [].
apply: constant; exact: is_cpmap.
Qed.

Lemma return_continuation x (a : nat -> Branch x) b
    (F : nat -> forall m, ReturnBranch m) G :
  coupled a b -> (forall m, Along (fun n => F n m) (G m)) ->
  Along (fun n => follow_return (a n) (F n)) (follow_return b G).
Proof.
move=> [[A ->]|[m [f [g [A [-> H]]]]]] K.
- left; split=> // n; by rewrite A.
case: (K m)=> [[B D]|[k [w [u [v [B [D L]]]]]]].
- left; split; [move=> n; rewrite A /follow_return B |rewrite /follow_return D]; by [].
right; exists k, w, (fun n => CPMap.clone _ _ (u n :o f n) _), (CPMap.clone _ _ (v :o g) _).
split; first by move=> n; rewrite A /follow_return B.
split; first by rewrite /follow_return D.
exact: comp_limit L H.
Qed.

Definition paired (A : nat -> Instrument) B :=
  forall x r, coupled (fun n => A n x r) (B x r).

Lemma loops o e A B : paired A B ->
  paired (fun n m r => loop o e (A n) r m) (fun m r => loop o e B r m).
Proof.
move=> H x r; elim: r x=> [|i|r IH|r I s J] x; try exact: same.
cbn [loop]; case: typed_value=> [[|]|]; try exact: same.
apply: continuation; last exact: J.
apply: continuation; [exact: H |by move=> m; exact: same].
Qed.

Definition together (R : nat -> Replies) (S : Replies) :=
  forall p args views x r, Along (fun n => R n p args views x r) (S p args views x r).

Lemma commands R S o c : together R S ->
  paired (fun n => run (R n) o c) (run S o c).
Proof.
move=> H; induction c; cbn [run]; try by move=> x r; exact: same.
- move=> x r; case: r=> [|i|r|i j]; try exact: same.
  apply: continuation; [exact: IHc1 |by move=> m; exact: IHc2].
- move=> x r; case: r=> [|i|r|i j]; try exact: same.
  apply: continuation; [exact: IHc |by move=> m; exact: same].
- move=> x r; rewrite /conditional.
  case: r=> [|i|r|i j]; try exact: same.
  case: typed_value=> [[|]|]; last exact: same.
  + apply: continuation; [exact: IHc1 |by move=> m; exact: same].
  + apply: continuation; [exact: IHc2 |by move=> m; exact: same].
- exact: loops IHc.
- move=> x r; rewrite /dispatch.
  case: r=> [|i|r|i j]; try exact: same.
  case: values_of=> [args|]; last exact: same.
  case: checked_registers=> [views|]; last exact: same.
  apply: write.
  exact: H.
Qed.

Lemma procedures R S : together R S -> together (fun n => lift (R n)) (lift S).
Proof.
move=> H p args views x r.
apply: return_continuation; first exact: same.
move=> m; apply: return_continuation; first exact: commands _ _ H m r.
by move=> k; exact: same_return.
Qed.

Lemma entry_limit x y (a : nat -> Branch x) b :
  coupled a b -> IncreasingLimit (fun n => CQComposition.entry y (a n))
    (CQComposition.entry y b).
Proof.
move=> [[A ->]|[m [f [g [A [-> H]]]]]].
- have -> : a = fun _ => None by apply: funext.
  apply: constant; exact: is_cpmap.
have -> : a = fun n => Some (existT _ m (f n)) by apply: funext.
case: (classic (m = y))=> [E|N].
- subst y.
  rewrite /CQComposition.entry.
  under eq_fun do rewrite CQComposition.channel_at_self.
  by rewrite CQComposition.channel_at_self.
- rewrite /CQComposition.entry.
  under eq_fun do rewrite (CQComposition.channel_at_different _ N).
  rewrite (CQComposition.channel_at_different _ N).
  apply: constant; exact: is_cpmap.
Qed.

Lemma output_limit x y v (a : nat -> ReturnBranch x) b :
  Along a b -> IncreasingLimit (fun n => output y v (a n)) (output y v b).
Proof.
move=> [[A ->]|[m [w [f [g [A [-> H]]]]]]].
- have -> : a = fun _ => None by apply: funext.
  apply: constant; exact: is_cpmap.
have -> : a = fun n => Some (existT _ m (f n), w) by apply: funext.
rewrite /output /result_at; cbn [fst snd].
destruct (excluded_middle_informative (w = v)); last by apply: constant; exact: is_cpmap.
apply: (@entry_limit x y (fun n => Some (existT _ m (f n))) (Some (existT _ m g))).
by right; exists m, f, g.
Qed.

Lemma cmd_limit A B x y : paired A B -> Safe B ->
  IncreasingLimit (fun n => block (A n) x y) (block B x y).
Proof.
move=> H U.
apply: (@sum_limit _ _ _ (fun n r => CQComposition.entry y (A n x r))
  (fun r => CQComposition.entry y (B x r))).
- by move=> r; exact: entry_limit (H x r).
- exact: summable_at U.
Qed.

Lemma proc_limit R S p args views x y v : together R S -> SafeEnv S ->
  IncreasingLimit (fun n => blocks (R n) p args views x y v) (blocks S p args views x y v).
Proof.
move=> H U.
apply: (@sum_limit _ _ _ (fun n r => output y v (R n p args views x r))
  (fun r => output y v (S p args views x r))).
- by move=> r; exact: output_limit (H p args views x r).
- exact: blocks_summable U p args views x y v.
Qed.

Definition tends (F : nat -> Environment) G :=
  forall p args views x y v, IncreasingLimit (fun n => operator (F n) p args views x y v)
    (operator G p args views x y v).

Lemma represent F G : tends F G ->
  exists (R : nat -> Replies) (S : Replies) (U : forall n, SafeEnv (R n)) (V : SafeEnv S),
  (forall n, project (U n) = F n) /\ project V = G /\ together R S.
Proof.
move=> H.
have [R [S [U [V [A [B C]]]]]] :=
  @EncodeAlong (fun n => operator (F n)) (operator G) (fun n => valid (F n)) (valid G) H.
exists R, S, U, V.
split; first by move=> n; apply: ext; exact: A.
split; [by apply: ext |exact: C].
Qed.

Definition converges (A : nat -> Kernel) (B : Kernel) :=
  forall x y, IncreasingLimit (fun n => A n x y) (B x y).

Theorem D_continuous F G o c : tends F G ->
  converges (fun n => D (F n) o c) (D G o c).
Proof.
move=> /represent [R [S [U [V [A [B C]]]]]] x y.
have E : (fun n => D (F n) o c x y) = (fun n => block (run (R n) o c) x y).
  by apply: funext=> n; rewrite -A command_step.
rewrite E -B command_step.
exact: cmd_limit (commands o c C) (run_safe _ _ V).
Qed.

Theorem Phi_continuous F G : tends F G -> tends (fun n => Phi (F n)) (Phi G).
Proof.
move=> /represent [R [S [U [V [A [B C]]]]]] p args views x y v.
have E : (fun n => operator (Phi (F n)) p args views x y v) =
  (fun n => blocks (lift (R n)) p args views x y v).
  by apply: funext=> n; rewrite -A procedure_step.
rewrite E -B procedure_step.
exact: proc_limit (procedures C) (lift_safe V).
Qed.

Lemma block_valid A : Safe A -> CQWhile.valid (block A).
Proof.
move=> H; split; first by move=> x y; exact: block_cp H.
move=> x rho xs P D.
have E : (fun y => block A x y rho) =
  aggregate_state (fun r => apply_branch rho (A x r)).
  apply: functional_extensionality_dep=> y.
  exact: aggregate_apply (summable_at x y H).
rewrite E.
exact: aggregate_mass_bound (H x rho P) D.
Qed.

Theorem D_valid P o c : CQWhile.valid (D P o c).
Proof.
apply: block_valid; exact: run_safe (encode_safe (valid P)).
Qed.

Definition step o e (A : Instrument) (K : Kernel) : Kernel := fun x =>
  match typed_value bool o (build_state x 0) e with
  | Some true => after_first (scoped A x) K
  | Some false => block (deterministic skip) x
  | None => block empty x
  end.

Definition Psi P o e c := step o e (run (routes P) o c).

Lemma step_valid o e A K : Safe A -> CQWhile.valid K -> CQWhile.valid (step o e A K).
Proof.
move=> U V.
have M : CQWhile.valid (block (deterministic skip)) :=
  block_valid (run_safe o CSkip empty_replies_safe).
have Z := block_valid empty_safe.
split.
- move=> x y; rewrite /step; case: typed_value=> [[|]|].
  + apply: Kernels.sum_cp; first exact: CQWhile.post_sum (scoped_safe U) V.
    move=> r; case: (scoped A x r)=> [[m F]|] /=; last exact: is_cpmap.
    rewrite cpmapE; apply: cqstate.comp_so_ge0; rewrite geso0_cpE.
    * exact: (proj1 V m y).
    * exact: is_cpmap.
  + exact: (proj1 M).
  + exact: (proj1 Z).
- move=> x rho xs P D; rewrite /step; case: typed_value=> [[|]|].
  + exact: (@CQWhile.continuation_mass K V (scoped A) x (scoped_safe U) rho P xs D).
  + exact: (proj2 M x rho xs P D).
  + exact: (proj2 Z x rho xs P D).
Qed.

Lemma step_mono o e A B K L :
  Safe A -> Safe B -> CQWhile.valid K -> CQWhile.valid L ->
  refines A B -> CQWhile.below K L -> CQWhile.below (step o e A K) (step o e B L).
Proof.
move=> U V W Z H T x y.
rewrite /step; case: typed_value=> [[|]|]; try exact: lexx.
apply: (@continuation_order x y (scoped A) (scoped B) (fun m => K m y) (fun m => L m y)).
- exact: scoped_safe U.
- exact: scoped_safe V.
- exact: scoped_mono U V H.
- exact: CQWhile.post_sum (scoped_safe U) W.
- exact: CQWhile.post_sum (scoped_safe V) Z.
- by move=> m; exact: (proj1 W).
- by move=> m; exact: T.
Qed.

Lemma step_block o e A B : Safe A -> Safe B ->
  block (loop_step o e A B) = step o e A (block B).
Proof.
move=> U V; apply: functional_extensionality_dep=> x.
apply: functional_extensionality_dep=> y.
rewrite /step /block stepE.
case: typed_value=> [[|]|] //.
exact: sequenceE x y (scoped_safe U) V.
Qed.

Theorem Psi_valid P o e c K :
  CQWhile.valid K -> CQWhile.valid (Psi P o e c K).
Proof.
move=> H; exact: step_valid (run_safe _ _ (encode_safe (valid P))) H.
Qed.

Theorem Psi_mono P Q o e c K L :
  leq P Q -> CQWhile.valid K -> CQWhile.valid L -> CQWhile.below K L ->
  CQWhile.below (Psi P o e c K) (Psi Q o e c L).
Proof.
move=> H V W T.
exact: step_mono (run_safe _ _ (encode_safe (valid P)))
  (run_safe _ _ (encode_safe (valid Q))) V W (D_mono o c H) T.
Qed.

Lemma post_limit x y (a : nat -> Branch x) b F G :
  coupled a b -> converges F G ->
  IncreasingLimit (fun n => post y (F n) (a n)) (post y G b).
Proof.
move=> [[A ->]|[m [f [g [A [-> H]]]]]] L.
- have -> : a = fun _ => None by apply: funext.
  apply: constant; exact: is_cpmap.
have -> : a = fun n => Some (existT _ m (f n)) by apply: funext.
exact: comp_limit (L m y) H.
Qed.

Lemma step_limit o e A B F G : paired A B -> Safe B -> converges F G ->
  CQWhile.valid G -> converges (fun n => step o e (A n) (F n)) (step o e B G).
Proof.
move=> H U L V x y; rewrite /step.
case: typed_value=> [[|]|].
- apply: (@sum_limit _ _ _ (fun n r => post y (F n) (scoped (A n) x r))
    (fun r => post y G (scoped B x r))).
  + move=> r; apply: post_limit; last exact: L.
    apply: continuation; [exact: H |by move=> m; exact: same].
  + exact: CQWhile.post_sum (scoped_safe U) V.
- apply: constant; exact: block_cp (run_safe o CSkip empty_replies_safe).
- apply: constant; exact: block_cp empty_safe.
Qed.

Theorem Psi_step R (H : SafeEnv R) o e c K : CQWhile.valid K ->
  Psi (project H) o e c K = step o e (run R o c) K.
Proof.
move=> V.
have U := run_safe o c (encode_safe (valid (project H))).
have W := run_safe o c H.
have T : refines (run (routes (project H)) o c) (run R o c).
  by move=> x y; change (D (project H) o c x y ⊑ block (run R o c) x y);
    rewrite command_step; exact: lexx.
have T' : refines (run R o c) (run (routes (project H)) o c).
  by move=> x y; change (block (run R o c) x y ⊑ D (project H) o c x y);
    rewrite command_step; exact: lexx.
have B : CQWhile.below K K by move=> x y; exact: lexx.
apply: functional_extensionality_dep=> x; apply: functional_extensionality_dep=> y.
apply: le_anti; apply/andP; split.
- exact: (@step_mono o e _ _ _ _ U W V V T B x y).
- exact: (step_mono o e W U V V T' B x y).
Qed.

Theorem Psi_continuous F G o e c X Y :
  tends F G -> converges X Y -> (forall n, CQWhile.valid (X n)) -> CQWhile.valid Y ->
  converges (fun n => Psi (F n) o e c (X n)) (Psi G o e c Y).
Proof.
move=> /represent [R [S [U [V [A [B C]]]]]] H W Z.
have E : (fun n => Psi (F n) o e c (X n)) = (fun n => step o e (run (R n) o c) (X n)).
  by apply: funext=> n; rewrite -A Psi_step //.
rewrite E -B (Psi_step V o e c Z).
exact: step_limit (commands o c C) (run_safe _ _ V) H Z.
Qed.

Fixpoint unfold_loop P o e c n : Kernel :=
  if n is S k then Psi P o e c (unfold_loop P o e c k) else block empty.

Lemma unfold_loopE P o e c n :
  unfold_loop P o e c n = block (loop_iter n o e (run (routes P) o c)).
Proof.
elim: n=> [|n IH]; first by [].
cbn [unfold_loop loop_iter].
rewrite IH step_block //.
- exact: run_safe (encode_safe (valid P)).
- exact: loop_iter_safe (run_safe _ _ (encode_safe (valid P))).
Qed.

Theorem loop_lub P o e c :
  converges (unfold_loop P o e c) (D P o (CWhile e c)).
Proof.
have E : unfold_loop P o e c =
  (fun n => block (loop_iter n o e (run (routes P) o c))) by apply: funext=> n;
    exact: unfold_loopE.
rewrite E; move=> x y.
exact: (NativeOrder.loop_limit o e x y (run_safe o c (encode_safe (valid P)))).
Qed.

Theorem loop_fixed P o e c :
  D P o (CWhile e c) = Psi P o e c (D P o (CWhile e c)).
Proof.
have H := run_safe o c (encode_safe (valid P)).
rewrite /Psi -(step_block o e H (loop_safe o e H)).
congr (block _); apply: functional_extensionality_dep=> x; apply: funext=> r.
exact: CQWhile.loop_unfold.
Qed.

Lemma unfold_valid P o e c n : CQWhile.valid (unfold_loop P o e c n).
Proof.
rewrite unfold_loopE; apply: block_valid.
exact: loop_iter_safe (run_safe _ _ (encode_safe (valid P))).
Qed.

Theorem loop_least P o e c K : CQWhile.valid K ->
  CQWhile.below (Psi P o e c K) K -> CQWhile.below (D P o (CWhile e c)) K.
Proof.
move=> U H x y.
apply/(stage_lub (loop_lub P o e c x y))=> n.
have I : CQWhile.below (unfold_loop P o e c n) K.
  elim: n=> [|n IH] a b.
  - change (sum (fun _ : Route => (0 : 'SO(Space a, Space b))) ⊑ K a b).
    rewrite summable_sum_cst0 geso0_cpE; exact: (proj1 U).
  - have R : leq P P by move=> p args views i j v; exact: lexx.
    exact: le_trans (Psi_mono o e c R (unfold_valid P o e c n) U IH a b) (H a b).
exact: I.
Qed.

Theorem iterate_tends : tends iterate NativeSemantics.solution.
Proof.
move=> p args views x y v.
have E : (fun n => operator (iterate n) p args views x y v) =
  (fun n => procedure_kernel n p args views x y v).
  by apply: funext=> n; rewrite iterateE.
rewrite E; exact: procedure_limit.
Qed.

Theorem unfold_continuous F G o e c n : tends F G ->
  converges (fun i => unfold_loop (F i) o e c n) (unfold_loop G o e c n).
Proof.
move=> H; elim: n=> [|n IH].
- move=> x y; apply: constant; exact: block_cp empty_safe.
- apply: Psi_continuous; [exact: H |exact: IH | |].
  + by move=> i; exact: unfold_valid.
  + exact: unfold_valid.
Qed.

(* The two nested suprema have exactly the same upper bounds. *)
Theorem loop_interchange o e c x y (T : 'SO(Space x, Space y)) :
  let W P := D P o (CWhile e c) x y in
  let A P n := unfold_loop P o e c n x y in
  (W NativeSemantics.solution ⊑ T <-> forall i, W (iterate i) ⊑ T) /\
  (W NativeSemantics.solution ⊑ T <-> forall n, A NativeSemantics.solution n ⊑ T) /\
  (W NativeSemantics.solution ⊑ T <-> forall n i, A (iterate i) n ⊑ T).
Proof.
move=> W A; split.
- exact: stage_lub (D_continuous o (CWhile e c) iterate_tends x y) T.
have E := stage_lub (loop_lub NativeSemantics.solution o e c x y) T.
split; first exact: E.
split.
- move=> H n.
  exact: (proj1 (stage_lub (unfold_continuous o e c n iterate_tends x y) T) (proj1 E H n)).
- move=> H; apply: (proj2 E)=> n.
  exact: (proj2 (stage_lub (unfold_continuous o e c n iterate_tends x y) T) (H n)).
Qed.

End NativeContinuity.
