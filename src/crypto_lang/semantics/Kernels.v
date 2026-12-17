(**md
# Kernels over indexed quantum spaces

A row may change the dimension of the quantum space. Its trace bound
is tested on finite sets of outputs and arbitrary positive inputs.
Indices can be uncountable. Increasing limits are taken in the induced
trace norm, component by component. compose_sup, associative and mass_action
give the kernel laws. loop_least and least_solution characterize iteration
from zero. interchange commutes the loop and procedure limits.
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
From quantum.example.relational Require Import cqstate coupling.
From Stdlib Require Import ProofIrrelevance FunctionalExtensionality.

Import GRing.Theory Num.Theory Order.POrderTheory HermitianTopology ExtNumTopology.
Import Summable.Exports.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope lfun_scope.

Lemma sum_apply (I : choiceType) (U V : chsType) (f : I -> 'SO(U, V)) rho :
  summable f -> sum f rho = sum (fun i => f i rho).
Proof.
move=> H.
have L : linear (fun E : 'SO(U, V) => E rho).
  by move=> a E F; rewrite !soE.
apply: (cqstate.cvg_linearP_sum L).
exact: norm_bounded_cvg H.
Qed.

Lemma cp_norm_trace (U V : chsType) (E : 'SO(U, V)) :
  E \is cpmap -> `|E| <= \Tr (E (\1 : 'End(U))).
Proof.
move=> CP; apply: itnorm_ler_ns=> // u unorm.
have P : E [>u; u<] \is psdlf := cp_psdP (CPMap_Build CP) (is_psdlf _).
rewrite psd_trfnorm //.
apply: lef_trlf; apply: (cp_preserve_order (CPMap_Build CP)).
apply: outp_le1.
by rewrite dotp_norm unorm expr1n.
Qed.

Lemma cp_trace_summable (I : choiceType) (U V : chsType) (f : I -> 'SO(U, V)) b :
  (forall i, f i \is cpmap) ->
  (forall A, psum (fun i => \Tr (f i (\1 : 'End(U)))) A <= b) -> summable f.
Proof.
move=> CP bound; apply: psum_ubounded_summable; exists b=> A.
apply: (le_trans _ (bound A)); rewrite /psum /normf.
apply: ler_sum=> i _.
exact (@cp_norm_trace U V (f (val i)) (CP (val i))).
Qed.

Lemma sum_order (I : choiceType) (U V : chsType) (f g : I -> 'SO(U, V)) :
  summable f -> summable g -> (forall i, f i ⊑ g i) -> sum f ⊑ sum g.
Proof.
move=> Sf Sg H; apply: lev_lim.
- exact: norm_bounded_cvg Sf.
- exact: norm_bounded_cvg Sg.
- move=> F; apply: lev_sum=> i _; exact: H.
Qed.

Lemma sum_cp (I : choiceType) (U V : chsType) (f : I -> 'SO(U, V)) :
  summable f -> (forall i, f i \is cpmap) -> sum f \is cpmap.
Proof.
move=> Sf H; rewrite cpmapE; apply: lim_gev_near.
- exact: norm_bounded_cvg Sf.
- near=> F; apply: sumv_ge0=> i _; rewrite geso0_cpE; exact: H.
Unshelve.
end_near.
Qed.

(* Trace bounds pass to pointwise limits over any proper filter. *)
Section Trace.
Variables (I : choiceType) (T : Type) (F : set_system T).
Context {FF : ProperFilter F}.

Lemma bound_lim (u : I -> T -> hermitian.C) b :
  (forall i, cvg (u i @ F)%classic) ->
  (forall t A, psum (fun i => u i t) A <= b) ->
  forall A, psum (fun i => lim (u i @ F)%classic) A <= b.
Proof.
move=> C B A; rewrite /psum -(lim_sum_apply_fset (F := F) (J := A) (f := u)) //.
apply: etlim_le; last by move=> t; apply: B.
by apply: is_cvg_sum_apply=> i _; apply: C.
Qed.

End Trace.

Record Index := Idx {
  label :> choiceType;
  space : label -> chsType
}.

Definition trace_bound (I : choiceType) (f : I -> hermitian.C) b :=
  forall A, psum f A <= b.

Lemma trace_summable (I : choiceType) (f : I -> hermitian.C) b :
  (forall i, 0 <= f i) -> trace_bound f b -> summable f.
Proof.
move=> H B; apply: psum_ubounded_summable; exists b=> A.
apply: (le_trans _ (B A)); rewrite /psum /normf.
by apply: ler_sum=> i _; rewrite ger0_norm.
Qed.

Definition Raw (X Y : Index) := forall (x : X) (y : Y), 'SO(space x, space y).

(* Equation (1). Testing all positive inputs is equivalent to bounding
   the finite sums of the adjoints applied to the output identities. *)
Lemma dual_bound X Y (F : Raw X Y) x :
  (forall rho, rho \is psdlf ->
    trace_bound (fun y => \Tr (F x y rho)) (\Tr rho)) <->
  (forall J, psum (fun y => (F x y)^*o \1) J ⊑ \1).
Proof.
have E rho J :
  \Tr (psum (fun y => (F x y)^*o \1) J \o rho) =
  psum (fun y => \Tr (F x y rho)) J.
  rewrite /psum linear_suml linear_sum /=.
  by apply: eq_bigr=> i _; rewrite -dualso_trlfEV comp_lfun1l.
split.
- move=> H J; apply/lef_psdtr=> rho P.
  by rewrite E comp_lfun1l; apply: H.
- move=> H rho P J.
  move: (elimT (lef_psdtr _ _) (H J) rho P).
  by rewrite E comp_lfun1l.
Qed.

Record Kernel (X Y : Index) := Pack {
  block :> forall (x : X) (y : Y), 'SO(space x, space y);
  positive : forall x y, block x y \is cpmap;
  contract : forall x rho, rho \is psdlf ->
    trace_bound (fun y => \Tr (block x y rho)) (\Tr rho)
}.

Section Properties.
Variables (X Y : Index) (K : Kernel X Y).

Lemma operation x y : block K x y \is cptn.
Proof.
apply/(cp_isqoP (CPMap_Build (positive K x y)))=> rho P.
by move: (contract K (x := x) P [fset y]%fset); rewrite psum1.
Qed.

Lemma bounded x y rho : rho \is psdlf -> \Tr (K x y rho) <= \Tr rho.
Proof.
move=> P.
exact: (elimT (cp_isqoP (CPMap_Build (positive K x y))) (operation x y)) rho P.
Qed.

End Properties.

Lemma limit_contract (X Y : Index) (T : Type) (F : set_system T)
    {FF : ProperFilter F} (A : T -> Raw X Y) :
  (forall x y, cvg (A t x y @[t --> F])%classic) ->
  (forall t x rho, rho \is psdlf ->
    trace_bound (fun y => \Tr (A t x y rho)) (\Tr rho)) ->
  forall x rho, rho \is psdlf ->
    trace_bound (fun y => \Tr (lim (A t x y @[t --> F])%classic rho)) (\Tr rho).
Proof.
move=> C B x rho P J.
pose u (y : Y) t := \Tr (A t x y rho).
have L (y : Y) : linear (fun E : 'SO(space x, space y) => \Tr (E rho)).
  by move=> a E D; rewrite !soE linearD linearZ.
have Cu y : cvg (u y @ F)%classic by apply: (linear_is_cvgP (L y) (C x y)).
have B0 := @bound_lim Y T F FF u (\Tr rho) Cu (fun t => B t x rho P) J.
move: B0.
by rewrite /psum; under eq_bigr do rewrite (linear_limP (L _) (C x _)).
Qed.

Section Composition.
Variables (X Y Z : Index) (K : Kernel X Y) (L : Kernel Y Z).

Definition term (x : X) (z : Z) (y : Y) := L y z :o K x y.

Lemma term_cp x z y : term x z y \is cpmap.
Proof.
rewrite cpmapE; apply: cqstate.comp_so_ge0; rewrite geso0_cpE; exact: positive.
Qed.

Lemma terms x z : summable (term x z).
Proof.
apply: (@cp_trace_summable _ _ _ _ (\Tr (\1 : 'End(space x)))).
- exact: term_cp.
- move=> A.
  apply: (le_trans _ (contract K (x := x) (is_psdlf _) A)).
  rewrite /psum; apply: ler_sum=> i _; rewrite /term soE.
  apply: bounded.
  exact (cp_psdP (CPMap_Build (positive K x (val i))) (is_psdlf (\1 : 'End(space x)))).
Qed.

Lemma finite_compose (A : {fset Y}) x rho : rho \is psdlf ->
  trace_bound (fun z => \Tr (psum (term x z) A rho)) (\Tr rho).
Proof.
move=> P J; rewrite /psum /term.
apply: (le_trans _ (contract K (x := x) P A)).
under eq_bigr do rewrite sum_soE linear_sum /=.
rewrite exchange_big /psum.
apply: ler_sum=> i _.
have H := cp_psdP (CPMap_Build (positive K x (val i))) P.
under eq_bigr do rewrite soE.
exact (contract L (x := val i) H J).
Qed.

Definition compose : Kernel X Z.
Proof.
refine (@Pack X Z (fun x z => sum (term x z)) _ _).
- move=> x z; exact: sum_cp (terms x z) (term_cp x z).
- apply: (@limit_contract X Z _ totally _ (fun A x z => psum (term x z) A)).
  + move=> x z.
    exact: norm_bounded_cvg (terms x z).
  + exact: finite_compose.
Defined.

End Composition.

Definition below {X Y} (K L : Kernel X Y) := forall x y, K x y ⊑ L x y.

Definition increasing {X Y} (f : nat -> Kernel X Y) :=
  forall m n, (m <= n)%N -> below (f m) (f n).

Lemma ext {X Y} (K L : Kernel X Y) : (forall x y, K x y = L x y) -> K = L.
Proof.
case: K L=> A p c [B q d] /= H.
have E : A = B by apply: functional_extensionality_dep=> x;
  apply: functional_extensionality_dep=> y; apply: H.
subst B.
f_equal; exact: proof_irrelevance.
Qed.

Lemma below_trans X Y (A B C : Kernel X Y) :
  below A B -> below B C -> below A C.
Proof.
move=> H G x y; exact: le_trans (H x y) (G x y).
Qed.

Lemma below_eq X Y (K L : Kernel X Y) : below K L -> below L K -> K = L.
Proof.
move=> H G; apply: ext=> x y; by apply: le_anti; rewrite H G.
Qed.

Definition zero X Y : Kernel X Y.
Proof.
refine (@Pack X Y (fun _ _ => 0) _ _).
- by move=> x y; rewrite cpmapE.
- move=> x rho P A; rewrite /psum; under eq_bigr do rewrite soE linear0.
  by rewrite big1 // psdlf_trlf.
Defined.

Lemma least X Y (K : Kernel X Y) : below (zero X Y) K.
Proof.
move=> x y; rewrite /= geso0_cpE; exact: positive.
Qed.

Section Supremum.
Variables (X Y : Index) (f : nat -> Kernel X Y).
Hypothesis inc : increasing f.

Lemma converges x y : cvgn (fun n => f n x y).
Proof.
apply: (@QOCPO.chainqo_cvg _ _ (fun n => QOperation_Build (operation (f n) x y))).
by move=> i; apply: inc.
Qed.

Definition sup : Kernel X Y.
Proof.
refine (@Pack X Y (fun x y => limn (fun n => f n x y)) _ _).
- move=> x y; rewrite cpmapE; apply: lim_gev_near.
  + exact: converges.
  + near=> n.
    rewrite geso0_cpE; exact: positive.
  Unshelve.
  end_near.
- apply: (@limit_contract X Y _ _ eventually_filter (fun n => block (f n))).
  + exact: converges.
  + move=> n x rho P; exact (contract (f n) (x := x) P).
Unshelve.
end_near.
Defined.

Lemma upper n : below (f n) sup.
Proof.
move=> x y; have I : nondecreasing_seq (fun i => f i x y).
  by move=> i j ij; exact: inc i j ij x y.
exact (nondecreasing_cvgn_lev I (@converges x y) n).
Qed.

Lemma lub K : (forall n, below (f n) K) -> below sup K.
Proof.
move=> H x y; apply: lim_lev_near.
- exact: converges.
- near=> n; exact: H n x y.
Unshelve.
end_near.
Qed.

End Supremum.

Section Continuity.
Variables (X Y Z : Index).

Lemma compose_mono (A A' : Kernel X Y) (B B' : Kernel Y Z) :
  below A A' -> below B B' -> below (compose A B) (compose A' B').
Proof.
move=> HA HB x z.
apply: (sum_order (terms A B x z) (terms A' B' x z))=> y.
apply: cqstate.leso_comp; [| |exact: HB |exact: HA];
  rewrite geso0_cpE; exact: positive.
Qed.

Variables (f : nat -> Kernel X Y) (g : nat -> Kernel Y Z).
Hypotheses (I : increasing f) (J : increasing g).

Lemma compose_inc : increasing (fun n => compose (f n) (g n)).
Proof.
by move=> m n mn; apply: compose_mono; [apply: I | apply: J].
Qed.

Lemma compose_sup :
  sup compose_inc = compose (sup I) (sup J).
Proof.
apply: ext=> x z.
pose s (n : nat) := Summable.build (terms (f n) (g n) x z).
have C : cvgn s.
  apply: (snondecreasing_norm_is_cvgn (@choinorm_ge0_add _ _)
    (b := \Tr (\1 : 'End(space x)))).
  - move=> m n mn.
    apply/lesP=> y.
    apply: cqstate.leso_comp; [| |exact: J m n mn y z |exact: I m n mn x y];
      rewrite geso0_cpE; exact: positive.
  - move=> n; change (lim (psum (normf (s n)) @ totally)%classic <= \Tr (\1 : 'End(space x)));
      apply: etlim_le.
    + exact: summable_norm_is_cvg.
    + move=> A.
      apply: (le_trans _ (contract (f n) (x := x) (is_psdlf _) A)).
      rewrite /psum /normf; apply: ler_sum=> i _.
      apply: (le_trans (cp_norm_trace (term_cp (f n) (g n) x z (val i)))).
      rewrite /term soE.
      apply: bounded.
      exact (cp_psdP (CPMap_Build (positive (f n) x (val i))) (is_psdlf (\1 : 'End(space x)))).
change (limn (fun n => sum (s n)) = sum (term (sup I) (sup J) x z)).
rewrite (summable_sum_lim (f := s)) //.
apply: cqstate.eq_sum=> y.
rewrite -summableE_lim // /s /= /term.
rewrite so_comp_lim //; exact: converges.
Qed.

End Continuity.

Section Single.
Variables (U : chsType) (Y : Index) (y : Y) (E : 'QO(U, space y)).

Definition point (z : Y) : 'SO(U, space z) :=
  if @eqP _ y z is ReflectT h then
    eq_rect y (fun w => 'SO(U, space w)) E z h
  else 0.

Lemma point_same : point y = E.
Proof.
rewrite /point; case: eqP=> [h|//].
by have -> : h = erefl y := proof_irrelevance _ _ _.
Qed.

Lemma point_other z : z != y -> point z = 0.
Proof.
rewrite /point eq_sym; by case: eqP.
Qed.

Lemma point_cp z : point z \is cpmap.
Proof.
case: (eqVneq z y)=> [->|N].
- rewrite point_same.
  exact: is_cpmap.
- by rewrite point_other // cpmapE.
Qed.

Lemma point_contract rho : rho \is psdlf ->
  trace_bound (fun z => \Tr (point z rho)) (\Tr rho).
Proof.
move=> P A; rewrite /psum; case B: (y \in A).
- pose i : A := FSetSub B.
  rewrite (bigD1 i) //= /i /= point_same.
  rewrite big1 ?addr0. 2: exact (qo_trlfE E P).
  move=> j N.
  rewrite point_other ?soE ?linear0 //.
- rewrite big1; last exact: psdlf_trlf.
  move=> i _.
  rewrite point_other ?soE ?linear0 //.
  by apply/negP=> /eqP H; move: (valP i); rewrite H B.
Qed.

End Single.

Definition identity X : Kernel X X :=
  @Pack X X (fun x => @point (space x) X x (QOperation.clone _ _ \:1 _))
    (fun x => @point_cp _ _ x _) (fun x => @point_contract _ _ x _).

Lemma left_unit X Y (K : Kernel X Y) : compose (identity X) K = K.
Proof.
apply: ext=> x y /=; rewrite /term /= (fin_supp_sum (S := [fset x]%fset)).
- by move=> z; rewrite inE=> N; rewrite point_other // comp_so0r.
- by rewrite psum1 point_same comp_so1r.
Qed.

Lemma right_unit X Y (K : Kernel X Y) : compose K (identity Y) = K.
Proof.
apply: ext=> x y /=; rewrite /term /= (fin_supp_sum (S := [fset y]%fset)).
- by move=> z; rewrite inE=> N; rewrite point_other ?comp_so0l // eq_sym.
- by rewrite psum1 point_same comp_so1l.
Qed.

Section Associativity.
Variables (X Y Z W : Index) (K : Kernel X Y) (L : Kernel Y Z) (M : Kernel Z W).
Variables (x : X) (w : W).

Definition triple (p : Y * Z) :=
  M p.2 w :o (L p.1 p.2 :o K x p.1).

Lemma triple_sum : summable triple.
Proof.
apply: (@cp_trace_summable _ _ _ _ (\Tr (\1 : 'End(space x)))).
- move=> p; rewrite cpmapE; apply: cqstate.comp_so_ge0.
  + rewrite geso0_cpE; exact: positive.
  + rewrite geso0_cpE; exact: term_cp.
- move=> A.
  pose S := (fst @` A)%fset.
  pose T := (snd @` A)%fset.
  apply: (le_trans (y := psum (fun p => \Tr (triple p \1))
    [fset ((y, z) : Y * Z) | y in S, z in T]%fset)).
  + apply: psum_ler.
    * move=> [y z] _; rewrite /triple !soE /=.
      apply: psdlf_trlf; apply: (cp_psdP (CPMap_Build (positive M z w))).
      apply: (cp_psdP (CPMap_Build (positive L y z))).
      apply: (cp_psdP (CPMap_Build (positive K x y))).
      exact: is_psdlf.
    * apply/fsubsetP=> [[y z] H]; rewrite !inE.
      by apply/andP; split; apply/imfsetP; exists (y, z).
  + rewrite coupling.psum_rect.
    apply: (le_trans _ (contract K (x := x) (is_psdlf _) S)).
    rewrite /psum; apply: ler_sum=> i _.
    have P := cp_psdP (CPMap_Build (positive K x (val i))) (is_psdlf (\1 : 'End(space x))).
    apply: (le_trans _ (contract L (x := val i) P T)).
    rewrite /psum; apply: ler_sum=> j _; rewrite /triple !soE /=.
    apply: bounded.
    exact (cp_psdP (CPMap_Build (positive L (val i) (val j))) P).
Qed.

Lemma assoc_block :
  compose (compose K L) M x w = compose K (compose L M) x w.
Proof.
transitivity (sum triple).
- rewrite (coupling.sum_curry_swap triple_sum) /= /term /triple.
  apply: cqstate.eq_sum=> z /=.
  exact: (cqstate.cvg_linearP_sum (linear_comp_so _) (norm_bounded_cvg (terms K L x z))).
- rewrite (coupling.sum_curry triple_sum) /= /term /triple.
  apply: cqstate.eq_sum=> y /=.
  rewrite (cqstate.cvg_linearP_sum (linear_compr_so (K x y))
    (norm_bounded_cvg (terms L M y w))).
  by apply: cqstate.eq_sum=> z /=; rewrite comp_soA.
Qed.

End Associativity.

Theorem associative X Y Z W (K : Kernel X Y) (L : Kernel Y Z) (M : Kernel Z W) :
  compose (compose K L) M = compose K (compose L M).
Proof.
apply: ext=> x w.
exact: assoc_block.
Qed.

(* A state is allowed to have uncountably many possible labels.
   Summability of its scalar trace family forces the support to be countable. *)
Record State (X : Index) := Mixed {
  density :> forall x : X, 'End(space x);
  psd : forall x, density x \is psdlf;
  normal : trace_bound (fun x => \Tr (density x)) 1
}.

Definition mass X (s : State X) := sum (fun x => \Tr (s x)).

Lemma state_sum X (s : State X) : summable (fun x => \Tr (s x)).
Proof.
apply: (trace_summable _ (normal s)).
by move=> x; apply: psdlf_trlf; apply: psd.
Qed.

Lemma state_countable X (s : State X) : countable [set x | s x != 0].
Proof.
apply: (sub_countable _ (summable_countn0 (Summable.build (state_sum s)))).
apply: subset_card_le=> x; rewrite /suppf /= -psd_trfnorm ?normr_eq0 //.
exact: psd.
Qed.

Lemma row_countable X Y (K : Kernel X Y) x : countable [set y | K x y != 0].
Proof.
have S : summable (fun y => \Tr (K x y \1)).
  apply: (trace_summable _ (contract K (x := x) (is_psdlf _))).
  move=> y; apply: psdlf_trlf.
  exact (cp_psdP (CPMap_Build (positive K x y)) (is_psdlf (\1 : 'End(space x)))).
apply: (sub_countable _ (summable_countn0 (Summable.build S))).
apply: subset_card_le=> y N; apply/negP=> /eqP H.
move: (cp_norm_trace (positive K x y)).
rewrite /= in H.
by rewrite H normr_le0 => /eqP E; move: N; rewrite /= E eqxx.
Qed.

Lemma mass_le X (s : State X) : mass s <= 1.
Proof.
apply: etlim_le; [exact: norm_bounded_cvg (state_sum s) |exact: normal].
Qed.

Lemma partial_mass X (s : State X) A : psum (fun x => \Tr (s x)) A <= mass s.
Proof.
apply: etnondecreasing_fset_cvg_le; last exact: norm_bounded_cvg (state_sum s).
move=> B D BD; apply: psum_ler=> // i _.
apply: psdlf_trlf.
exact: psd.
Qed.

Section Action.
Variables (X Y : Index) (K : Kernel X Y) (s : State X).

Definition image y (x : X) := K x y (s x).

Lemma image_psd y x : image y x \is psdlf.
Proof.
exact (cp_psdP (CPMap_Build (positive K x y)) (psd s x)).
Qed.

Lemma image_sum y : summable (image y).
Proof.
apply: psum_ubounded_summable; exists (mass s)=> A.
apply: (le_trans _ (partial_mass s A)); rewrite /psum /normf.
apply: ler_sum=> i _.
rewrite psd_trfnorm; first exact: image_psd.
apply: bounded.
exact: psd.
Qed.

Lemma output_bound : trace_bound (fun y => \Tr (sum (image y))) (mass s).
Proof.
pose u y A := \Tr (psum (image y) A).
have C y : cvg (u y @ totally)%classic.
  apply: linear_is_cvg; exact: norm_bounded_cvg (image_sum y).
have H A J : psum (fun y => u y A) J <= mass s.
  apply: (le_trans _ (partial_mass s A)); rewrite /psum /u /psum.
  under eq_bigr do rewrite linear_sum /=.
  rewrite exchange_big; apply: ler_sum=> i _.
  exact (contract K (x := val i) (psd s (val i)) J).
move=> J; have B := @bound_lim Y _ totally _ u (mass s) C H J.
move: B.
rewrite /psum /u.
under eq_bigr do rewrite (linear_lim _ (norm_bounded_cvg (image_sum _))).
move=> H0.
apply: H0.
Qed.

Definition action : State Y.
Proof.
refine (@Mixed Y (fun y => sum (image y)) _ _).
- move=> y; rewrite psdlfE; apply: lim_gev_near.
  + exact: norm_bounded_cvg (image_sum y).
  + near=> A; apply: sumv_ge0=> i _; rewrite -psdlfE; exact: image_psd.
  Unshelve.
  end_near.
- move=> J; exact: le_trans (output_bound J) (mass_le s).
Unshelve.
end_near.
Defined.

Theorem mass_action : mass action <= mass s.
Proof.
apply: etlim_le; [exact: norm_bounded_cvg (state_sum action) |exact: output_bound].
Qed.

End Action.

(* Row selection supports classical tests and scope exit indexed by the
   caller. A deterministic relabelling is composition with point rows. *)
Definition select (X Y : Index) (f : X -> Kernel X Y) : Kernel X Y :=
  @Pack X Y (fun x => f x x) (fun x => positive (f x) x)
    (fun x => @contract _ _ (f x) x).

Lemma select_mono (X Y : Index) (f g : X -> Kernel X Y) :
  (forall x, below (f x) (g x)) -> below (select f) (select g).
Proof.
move=> H x y.
exact (H x x y).
Qed.

Lemma composeE X Y Z (K : Kernel X Y) (L : Kernel Y Z) x z :
  compose K L x z = sum (fun y => L y z :o K x y).
Proof.
by [].
Qed.

Lemma sup_constant X Y (K : Kernel X Y) :
  @increasing X Y (fun _ => K).
Proof.
by move=> m n _ x y; exact: lexx.
Qed.

Lemma supK X Y (K : Kernel X Y) : sup (sup_constant K) = K.
Proof.
apply: ext=> x y /=.
by rewrite lim_cst.
Qed.

Lemma sup_unique X Y (f : nat -> Kernel X Y) (h : increasing f) K :
  (forall n, below (f n) K) ->
  (forall B, (forall n, below (f n) B) -> below K B) -> sup h = K.
Proof.
move=> U S.
apply: below_eq; [exact: lub U |apply: S=> n; exact: upper].
Qed.

Local Opaque compose identity zero.

Section Loop.
Variable X : Index.
Variable test : X -> option bool.

Definition branch (A B : Kernel X X) := select (fun x =>
  match test x with
  | Some true => A
  | Some false => B
  | None => zero X X
  end).

Lemma branch_mono A A' B B' :
  below A A' -> below B B' -> below (branch A B) (branch A' B').
Proof.
move=> H G; apply: select_mono=> x.
case: (test x)=> [[|]|]; [exact H |exact G |exact (least (zero X X))].
Qed.

Lemma branch_inc f g : increasing f -> increasing g ->
  increasing (fun n => branch (f n) (g n)).
Proof.
move=> H G i j L.
exact: branch_mono (H i j L) (G i j L).
Qed.

Lemma branch_sup f g (H : increasing f) (G : increasing g) :
  sup (branch_inc H G) = branch (sup H) (sup G).
Proof.
apply: ext=> x y /=; rewrite /branch /=.
case: (test x)=> [[|]|]; [reflexivity|reflexivity|by rewrite lim_cst].
Qed.

Definition step (B W : Kernel X X) := branch (compose B W) (identity X).

Lemma step_mono B B' W W' :
  below B B' -> below W W' -> below (step B W) (step B' W').
Proof.
move=> H G; apply: branch_mono; first exact: compose_mono H G.
by move=> x y; exact: lexx.
Qed.

Lemma step_inc f g : increasing f -> increasing g ->
  increasing (fun n => step (f n) (g n)).
Proof.
move=> H G m n mn; exact: step_mono (H m n mn) (G m n mn).
Qed.

Theorem step_sup f g (H : increasing f) (G : increasing g) :
  sup (step_inc H G) = step (sup H) (sup G).
Proof.
have E := branch_sup (compose_inc H G) (sup_constant (identity X)).
rewrite compose_sup supK in E.
apply: (Logic.eq_trans _ E).
by apply: ext=> x y.
Qed.

Fixpoint unroll n (B : Kernel X X) :=
  if n is m.+1 then step B (unroll m B) else zero X X.

Lemma unroll_inc B : increasing (fun n => unroll n B).
Proof.
move=> m n; elim: m n=> [|m IH] n H; first exact: least.
case: n H=> [|n] //= L; apply: step_mono; last exact: IH n L.
by move=> x y; exact: lexx.
Qed.

Definition loop B := sup (unroll_inc B).

Theorem loop_least B W : below (step B W) W -> below (loop B) W.
Proof.
move=> H; apply: lub=> n.
elim: n=> [|n IH]; first exact: least.
apply: (below_trans _ H); apply: step_mono; last exact IH.
by move=> x y; exact: lexx.
Qed.

Theorem loop_fixed B : loop B = step B (loop B).
Proof.
have E := step_sup (sup_constant B) (unroll_inc B).
rewrite supK in E.
rewrite /loop -E.
apply: below_eq; apply: lub=> n.
- case: n=> [|n]; first exact: least.
  exact: upper (step_inc (sup_constant B) (unroll_inc B)) n.
- exact: upper (unroll_inc B) n.+1.
Qed.

Lemma loop_mono B C : below B C -> below (loop B) (loop C).
Proof.
move=> H; apply: loop_least.
rewrite [X in below _ X](loop_fixed C).
apply: step_mono; first exact H.
by move=> x y; exact: lexx.
Qed.

Lemma loop_inc f : increasing f -> increasing (fun n => loop (f n)).
Proof.
move=> H m n L.
exact: loop_mono (H m n L).
Qed.

Theorem loop_sup f (H : increasing f) :
  sup (loop_inc H) = loop (sup H).
Proof.
apply: below_eq.
- apply: lub=> n; apply: loop_mono.
  exact: upper.
- apply: loop_least.
  rewrite -step_sup.
  apply: lub=> n; rewrite -loop_fixed.
  exact: upper (loop_inc H) n.
Qed.

End Loop.

(* A product may have infinitely many components and different argument
   and result spaces for each procedure. *)
Section Product.
Variables (I : Type) (A B : I -> Index).

Definition Family := forall i, Kernel (A i) (B i).

Definition refines (P Q : Family) := forall i, below (P i) (Q i).

Definition chain (f : nat -> Family) := forall i, increasing (fun n => f n i).

Definition join (f : nat -> Family) (H : chain f) : Family := fun i => sup (H i).

Lemma reflects P Q : refines P Q -> refines Q P -> P = Q.
Proof.
move=> H G; apply: functional_extensionality_dep=> i.
exact: below_eq (H i) (G i).
Qed.

Definition preserves X Y (F : Family -> Kernel X Y) :=
  forall P Q, refines P Q -> below (F P) (F Q).

Lemma mapped X Y (F : Family -> Kernel X Y) f :
  preserves F -> chain f -> increasing (fun n => F (f n)).
Proof.
move=> M H m n E; apply: M=> i.
exact: H i m n E.
Qed.

Record Continuous X Y (F : Family -> Kernel X Y) : Prop := {
  mono : preserves F;
  preserves_join : forall f (H : chain f), sup (mapped mono H) = F (join H)
}.

Lemma constant X Y (K : Kernel X Y) : Continuous (fun _ => K).
Proof.
have M : preserves (fun _ => K) by move=> P Q H x y; exact: lexx.
refine (@Build_Continuous _ _ _ M _).
move=> f H; apply: ext=> x y /=.
by rewrite lim_cst.
Qed.

Lemma component i : Continuous (fun P => P i).
Proof.
have M : preserves (fun P => P i) by move=> P Q H; exact: H i.
refine (@Build_Continuous _ _ _ M _).
move=> f H; by apply: ext=> x y.
Qed.

Lemma continuous_comp X Y Z (F : Family -> Kernel X Y) (G : Family -> Kernel Y Z) :
  Continuous F -> Continuous G -> Continuous (fun P => compose (F P) (G P)).
Proof.
move=> U V.
have M : preserves (fun P => compose (F P) (G P)).
  move=> P Q H; exact: compose_mono (mono U H) (mono V H).
refine (@Build_Continuous _ _ _ M _).
move=> f H.
have E := compose_sup (mapped (mono U) H) (mapped (mono V) H).
rewrite (preserves_join U H) (preserves_join V H) in E.
apply: (Logic.eq_trans _ E).
by apply: ext=> x y.
Qed.

Lemma continuous_select (X Y : Index) (F : X -> Family -> Kernel X Y) :
  (forall x, Continuous (F x)) -> Continuous (fun P => select (fun x => F x P)).
Proof.
move=> C.
have M : preserves (fun P => select (fun x => F x P)).
  move=> P Q H; apply: select_mono=> x.
  exact (mono (C x) H).
refine (@Build_Continuous _ _ _ M _).
move=> f H; apply: ext=> x y.
exact (f_equal (fun K : Kernel X Y => K x y) (preserves_join (C x) H)).
Qed.

Lemma continuous_branch X t (F G : Family -> Kernel X X) :
  Continuous F -> Continuous G -> Continuous (fun P => branch t (F P) (G P)).
Proof.
move=> U V.
have M : preserves (fun P => branch t (F P) (G P)).
  move=> P Q H; exact: branch_mono (mono U H) (mono V H).
refine (@Build_Continuous _ _ _ M _).
move=> f H.
have E := branch_sup t (mapped (mono U) H) (mapped (mono V) H).
rewrite (preserves_join U H) (preserves_join V H) in E.
apply: (Logic.eq_trans _ E).
by apply: ext=> x y.
Qed.

Lemma continuous_loop X t (F : Family -> Kernel X X) :
  Continuous F -> Continuous (fun P => loop t (F P)).
Proof.
move=> U.
have M : preserves (fun P => loop t (F P)).
  move=> P Q H; exact: loop_mono (mono U H).
refine (@Build_Continuous _ _ _ M _).
move=> f H.
have E := loop_sup t (mapped (mono U) H).
rewrite (preserves_join U H) in E.
apply: (Logic.eq_trans _ E).
by apply: ext=> x y.
Qed.

Variable Phi : Family -> Family.
Hypothesis continuous_phi : forall i, Continuous (fun P => Phi P i).

Fixpoint iterate n : Family :=
  if n is m.+1 then Phi (iterate m) else fun i => zero (A i) (B i).

Lemma iterate_chain : chain iterate.
Proof.
move=> i m n; move: i; elim: m n=> [|m IH] n i L; first exact: least.
case: n L=> [|n] //= L; apply: (mono (continuous_phi i))=> j.
exact: IH n j L.
Qed.

Definition solution := join iterate_chain.

Theorem fixed : solution = Phi solution.
Proof.
apply: functional_extensionality_dep=> i.
have E := preserves_join (continuous_phi i) iterate_chain.
apply: (Logic.eq_trans _ E).
apply: below_eq; apply: lub=> n.
- case: n=> [|n]; first exact: least.
  exact: upper (mapped (mono (continuous_phi i)) iterate_chain) n.
- exact (upper (@iterate_chain i) n.+1).
Qed.

Theorem least_solution Q : refines (Phi Q) Q -> refines solution Q.
Proof.
move=> H i; apply: lub=> n.
move: i; elim: n=> [|n IH] i; first exact: least.
apply: (below_trans _ (H i)).
exact (mono (continuous_phi i) IH).
Qed.

Lemma least_unique Q : refines (Phi Q) Q ->
  (forall P, refines (Phi P) P -> refines Q P) -> Q = solution.
Proof.
move=> H G; apply: reflects; last exact: least_solution H.
apply: G.
rewrite -fixed.
by move=> i x y; exact: lexx.
Qed.

End Product.

Theorem equal_components I (A B : I -> Index)
    (F G : Family A B -> Family A B)
    (H : forall i, Continuous (fun P => F P i))
    (J : forall i, Continuous (fun P => G P i)) i :
  (forall n, iterate F n i = iterate G n i) ->
  solution H i = solution J i.
Proof.
move=> E; apply: ext=> x y /=.
by under [in LHS]eq_fun do rewrite E.
Qed.

Section IteratedLimits.
Variable X : Index.
Variable t : X -> option bool.
Variable f : nat -> Kernel X X.
Hypothesis H : increasing f.

Lemma unroll_chain l : increasing (fun n => unroll t l (f n)).
Proof.
elim: l=> [|l IH]; first exact: sup_constant.
exact: step_inc H IH.
Qed.

Lemma unroll_sup l : sup (unroll_chain l) = unroll t l (sup H).
Proof.
elim: l=> [|l IH].
- by apply: ext=> x y /=; rewrite lim_cst.
- have E := step_sup t H (unroll_chain l).
  rewrite IH in E.
  apply: (Logic.eq_trans _ E).
  by apply: ext=> x y.
Qed.

Lemma inner_chain : increasing (fun l => sup (unroll_chain l)).
Proof.
by move=> m n mn; rewrite !unroll_sup; exact: unroll_inc t (sup H) m n mn.
Qed.

Theorem interchange : sup (loop_inc t H) = sup inner_chain.
Proof.
rewrite loop_sup.
apply: below_eq; apply: lub=> l.
- rewrite -[unroll _ _ _]unroll_sup.
  exact: upper inner_chain l.
- rewrite unroll_sup.
  exact: upper (unroll_inc t (sup H)) l.
Qed.

End IteratedLimits.

Definition Partial (X Y : Index) :=
  forall x : X, option { y : Y & 'QO(space x, space y) }.

Definition partial X Y (f : Partial X Y) : Kernel X Y.
Proof.
refine (@Pack X Y (fun x y =>
  if f x is Some (existT z E) then @point _ _ z E y else 0) _ _).
- move=> x y.
  case: (f x)=> [[z E]|]; first exact: point_cp.
  by rewrite cpmapE.
- move=> x rho P.
  case: (f x)=> [[z E]|]; first exact: point_contract.
  move=> J; rewrite /psum.
  under eq_bigr do rewrite soE linear0.
  by rewrite big1 // psdlf_trlf.
Defined.
