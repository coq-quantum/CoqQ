(**md
# Storage, operational rules and finite prefixes

A branch carries its unnormalised joint operator. The command interpreter
uses a finite route, and a call evaluates the actual procedure in the syntax.
Operational.derives_iff and Operational.procedure_iff characterise the rules.
Prefixes.returned_iff relates the continuation stack to complete routes.
The mass bounds include sampling, measurement and nonterminating programs.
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
From quantum.example.relational Require Import language cqstate.
From Stdlib Require Import List String Bool ClassicalDescription
  ClassicalEpsilon ProofIrrelevance.
From quantum.crypto_lang Require Import permission.

Import GRing.Theory Num.Theory Order.POrderTheory HermitianTopology ExtNumTopology.
Import ListNotations.

Unset Universe Polymorphism.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope lfun_scope.
Local Open Scope classical_set_scope.

Module Sampling.
Section Enumeration.
Variable T : choiceType.
Variable d : language.NDistr T.

Lemma distribution_support_countable : countable (suppf d).
Proof.
exact: (summable_countn0 (Summable.clone _ _ _ d _)).
Qed.

Definition support_code : T -> nat :=
  proj1_sig (cid (elimT (@countable_injP T (suppf d)) distribution_support_countable)).

Lemma support_code_injective : {in suppf d &, injective support_code}.
Proof.
exact: (proj2_sig (cid (elimT (@countable_injP T (suppf d)) distribution_support_countable))).
Qed.

Definition support_point := set_type (suppf d).

Definition support_index (x : support_point) := support_code (val x).

Definition support_decode (i : nat) : option support_point :=
  match pselect (exists x : support_point, support_index x = i) with
  | left H => Some (proj1_sig (cid H))
  | right _ => None
  end.

Lemma support_index_injective : injective support_index.
Proof.
move=> x y E; apply/val_inj.
apply: support_code_injective E.
- by rewrite inE; exact: (set_valP x).
- by rewrite inE; exact: (set_valP y).
Qed.

Lemma support_decode_index : pcancel support_index support_decode.
Proof.
move=> x; rewrite /support_decode.
case: pselect=> [H|H]; last by exfalso; apply H; exists x.
case: (cid H)=> y Hy /=.
by have ->: y = x by apply: support_index_injective.
Qed.

Lemma support_index_decode : ocancel support_decode support_index.
Proof.
move=> i; rewrite /support_decode.
by case: pselect=> [H|H] //; case: (cid H)=> x Hx /=.
Qed.

Definition sample_outcome (i : nat) : option T := omap val (support_decode i).

Definition sample_weight (i : nat) : hermitian.C :=
  if support_decode i is Some x then d (val x) else 0.

Lemma sample_weight_nonnegative i : 0 <= sample_weight i.
Proof.
rewrite /sample_weight; case: support_decode=> [x|] //; exact: vdistr_ge0.
Qed.

Lemma sample_weight_missing i : sample_outcome i = None -> sample_weight i = 0.
Proof.
by rewrite /sample_outcome /sample_weight; case: support_decode.
Qed.

Lemma sample_outcome_support i x : sample_outcome i = Some x -> d x != 0.
Proof.
rewrite /sample_outcome; case E: (support_decode i)=> [y|] /=; last discriminate.
intro H; injection H as Hx; subst x.
exact: (set_valP y).
Qed.

Lemma sample_outcome_weight i x : sample_outcome i = Some x -> sample_weight i = d x.
Proof.
rewrite /sample_outcome /sample_weight; case: (support_decode i)=> [y|] /=; last discriminate.
intro H; injection H as Hx; now subst x.
Qed.

Canonical support_choice := Choice.clone support_point _.

Definition include_support (x : T) : option support_point :=
  match pselect (exists y : support_point, val y = x) with
  | left H => Some (proj1_sig (cid H))
  | right _ => None
  end.

Lemma include_supportK : pcancel (fun x : support_point => val x) include_support.
Proof.
move=> x; rewrite /include_support.
case: pselect=> [H|H]; last by exfalso; apply H; exists x.
case: (cid H)=> y Hy /=.
have ->: y = x by apply/val_inj.
reflexivity.
Qed.

Lemma include_supportVK : ocancel include_support (fun x : support_point => val x).
Proof.
move=> x; rewrite /include_support.
by case: pselect=> [H|H] //; case: (cid H)=> y Hy /=.
Qed.

Lemma no_support_zero x : include_support x = None -> d x = 0.
Proof.
rewrite /include_support; case: pselect=> [H|H] // _.
apply/eqP; apply/negPn/negP=> E; apply H.
have Hx : x \in suppf d by rewrite inE.
by exists (SigSub Hx).
Qed.

Lemma support_summable : summable (fun x : support_point => d (val x)).
Proof.
apply/(cqstate.reindex_summableP include_supportK include_supportVK no_support_zero).
exact: vdistr_summable.
Qed.

Lemma support_sum : sum (fun x : support_point => d (val x)) = 1.
Proof.
rewrite -(cqstate.sum_reindex include_supportK include_supportVK no_support_zero
  support_summable).
exact: ndistr_sum.
Qed.

Lemma sample_weights_summable : summable sample_weight.
Proof.
apply/(cqstate.reindex_summableP support_decode_index support_index_decode).
- by move=> i; rewrite /sample_weight=> ->.
- have E : (sample_weight \o support_index)%FUN = (fun x : support_point => d (val x)).
    by apply/funext=> x; rewrite /comp /sample_weight support_decode_index.
  by rewrite E; exact: support_summable.
Qed.

Lemma sample_weights_sum : sum sample_weight = 1.
Proof.
have E : (sample_weight \o support_index)%FUN = (fun x : support_point => d (val x)).
  by apply/funext=> x; rewrite /comp /sample_weight support_decode_index.
rewrite (cqstate.sum_reindex support_decode_index support_index_decode).
- by move=> i; rewrite /sample_weight=> ->.
- by rewrite E; exact: support_summable.
- by rewrite E; exact: support_sum.
Qed.

Lemma sample_weights_norm : `|sum sample_weight| <= 1.
Proof.
by rewrite sample_weights_sum normr1.
Qed.

Lemma sample_weights_normalized : `|sum sample_weight| = 1.
Proof.
by rewrite sample_weights_sum normr1.
Qed.

Definition index_distribution : language.NDistr (Choice.clone nat _) :=
  language.vndistr_of_vdistr
    (@VDistr.build _ _ _ (Summable.build sample_weights_summable)
      sample_weight_nonnegative sample_weights_norm) sample_weights_normalized.

Lemma sample_weights_finite_bound (J : {fset nat}) : psum sample_weight J <= 1.
Proof.
change (psum index_distribution J <= 1).
exact: psum_le1_mu.
Qed.

End Enumeration.
End Sampling.

Definition sample_outcome {T : Type} (d : Distribution T) :=
  Sampling.sample_outcome d.

Definition sample_weight {T : Type} (d : Distribution T) :=
  Sampling.sample_weight d.

Lemma sample_weight_nonnegative T (d : Distribution T) i : 0 <= sample_weight d i.
Proof.
exact: Sampling.sample_weight_nonnegative.
Qed.

Lemma sample_weight_missing T (d : Distribution T) i :
  sample_outcome d i = None -> sample_weight d i = 0.
Proof.
exact: Sampling.sample_weight_missing.
Qed.

Lemma sample_outcome_weight T (d : Distribution T) i x :
  sample_outcome d i = Some x -> sample_weight d i = d x.
Proof.
exact: Sampling.sample_outcome_weight.
Qed.

Lemma sample_weights_finite_bound T (d : Distribution T) (J : {fset nat}) :
  psum (sample_weight d) J <= 1.
Proof.
exact: Sampling.sample_weights_finite_bound.
Qed.

Lemma sample_weights_sum T (d : Distribution T) : sum (sample_weight d) = 1.
Proof.
exact: Sampling.sample_weights_sum.
Qed.

(* A change of HB choice structure keeps the same outcome type and masses. *)
Section DistributionTransport.
Variable I : choiceType.
Variable mu : language.NDistr I.
Let J := Choice.clone {classic I} _.

Definition choice_forward (x : J) : I := x.

Definition choice_backward (x : I) : option J := Some x.

Lemma choice_forwardK : pcancel choice_forward choice_backward.
Proof.
by [].
Qed.

Lemma choice_backwardK : ocancel choice_backward choice_forward.
Proof.
by [].
Qed.

Lemma transported_summable : summable (fun x : J => mu x).
Proof.
apply/(cqstate.reindex_summableP choice_forwardK choice_backwardK).
- by move=> x.
- exact: vdistr_summable.
Qed.

Lemma transported_sum : sum (fun x : J => mu x) = 1.
Proof.
rewrite -(cqstate.sum_reindex choice_forwardK choice_backwardK).
- by move=> x.
- exact: transported_summable.
- exact: ndistr_sum.
Qed.

Lemma transported_nonnegative (x : J) : 0 <= mu x.
Proof.
exact: vdistr_ge0.
Qed.

Lemma transported_norm : `|sum (fun x : J => mu x)| <= 1.
Proof.
by rewrite transported_sum normr1.
Qed.

Lemma transported_normalized : `|sum (fun x : J => mu x)| = 1.
Proof.
by rewrite transported_sum normr1.
Qed.

Definition distribution_of : Distribution I :=
  language.vndistr_of_vdistr
    (@VDistr.build J _ _ (Summable.build transported_summable)
      transported_nonnegative transported_norm) transported_normalized.

Lemma distribution_ofE x : distribution_of x = mu x.
Proof.
reflexivity.
Qed.
End DistributionTransport.

Module SamplingPointMass.
Import Sampling.

Section PointMass.
Variable T : choiceType.
Variable d : language.NDistr T.

Definition point_weight (x : T) (i : nat) : hermitian.C :=
  if sample_outcome d i is Some y then
    if y == x then sample_weight d i else 0 else 0.

Lemma point_weight_sum x : sum (point_weight x) = d x.
Proof.
case E: (d x == 0).
- have Z : point_weight x = (fun _ : nat => 0).
    apply/funext=> i; rewrite /point_weight /sample_outcome /sample_weight.
    case: (support_decode d i)=> [y|] //=.
    case Y: (val y == x)=> //.
    move/eqP: Y=> Y; have H : d (val y) != 0 := set_valP y.
    by rewrite Y (eqP E) eqxx in H.
  by rewrite Z summable_sum_cst0 (eqP E).
- have Hx : x \in suppf d by rewrite inE; exact: negbT E.
  pose sx : support_point d := SigSub Hx.
  have P : point_weight x = cqstate.sunit_def (support_index sx) (d x).
    apply/funext=> i; rewrite /point_weight /sample_outcome /sample_weight /cqstate.sunit_def.
    case D: (support_decode d i)=> [y|] /=.
    + case Y: (val y == x).
      * move/eqP: Y=> Y.
        have Ys : y = sx by apply/val_inj.
        have Di : support_index sx = i.
          move: (support_index_decode d i); rewrite D /= Ys; exact.
        by rewrite -Di eqxx Y.
      * have Ni : i != support_index sx.
          apply/negP=>/eqP Hi; subst i.
          rewrite support_decode_index in D; injection D as Dy.
          by move: Y; rewrite -Dy /sx /= eqxx.
        by rewrite (negPf Ni).
    + have Ni : i != support_index sx.
        apply/negP=>/eqP Hi; subst i.
        by rewrite support_decode_index in D.
      by rewrite (negPf Ni).
  by rewrite P cqstate.sunit_sum.
Qed.

End PointMass.
End SamplingPointMass.

Lemma sample_point_mass T (d : Distribution T) (x : T) :
  sum (fun i => if sample_outcome d i is Some y then
    if @eq_op (Equality.clone {classic T} _) y x then sample_weight d i else 0 else 0) = d x.
Proof.
exact: SamplingPointMass.point_weight_sum.
Qed.

Local Close Scope classical_set_scope.

(* CoqQ's tensor product on finite program types has the computational
   product basis. Register that instance with its abstract partial trace. *)
Section TypeProduct.
Variables (A B : ihbFinType).

Local Notation HA := ('Hs A).
Local Notation HB' := ('Hs B).
Local Notation HAB := ('Hs (A * B)%type).

Lemma product_dim : dim HAB = (dim HA * dim HB')%N.
Proof.
by rewrite -!ihb_dim_cast card_prod.
Qed.

Definition product_tensor := @isTensorHermitianSpace.Build HA HB' HAB
  (@tentv A B) (@linear_tentv A B) (@linear_tentvr A B) (fun u v x y =>
    @tentv_dot A B u x v y) product_dim.

Definition product_space : HA ⊗h HB' :=
  TensorHermitianSpace.Pack (TensorHermitianSpace.Class product_tensor).

Definition discard (rho : 'End(HAB)) : 'End(HB') :=
  @ptracef1 HA HB' HB' product_space product_space rho.

Definition addzero (rho : 'End(HB')) : 'End(HAB) :=
  @tensor2.tenf _ _ _ _ product_space product_space
    [> t2tv (witness A); t2tv (witness A) <] rho.

Lemma discard_addzero rho : discard (addzero rho) = rho.
Proof.
by rewrite /discard /addzero ptracef1_tens outp_trlf onb_dot eqxx scale1r.
Qed.
End TypeProduct.

(* This includes entangled inputs and subnormalized measurement branches. *)
Lemma trace_discard (A B : ihbFinType) (rho : 'End('Hs (A * B)%type)) :
  \Tr (@discard A B rho) = \Tr rho.
Proof.
rewrite [rho](onb_lfun2id (@t2tv2_onbasis A B)) /discard !linear_sum /=.
apply: eq_bigr=> i _.
rewrite !linear_sum /=.
apply: eq_bigr=> j _.
rewrite !linearZ /=.
case: i=> a b; case: j=> c d.
rewrite /tentv_fun /=.
rewrite (@ptracef1_outp _ _ _ (product_space A B) (product_space A B)).
by rewrite linearZ /= !outp_trlf tentv_dot.
Qed.

Definition Layout := seq.seq (Root * qType).

Fixpoint layout_type (L : Layout) : qType :=
  if L is (_, t) :: rest then qreg.QPair t (layout_type rest) else QUnit.

Definition Density (L : Layout) := 'End('Ht (layout_type L)).

Definition QStore := { L : Layout & Density L }.

Definition empty_store : QStore :=
  existT Density [::] [> t2tv tt; t2tv tt <].

Definition allocate (L : Layout) (r : Root) (t : qType) (rho : Density L)
    : Density ((r, t) :: L) := @addzero (eval_qtype t) (eval_qtype (layout_type L)) rho.

Definition release (L : Layout) (r : Root) (t : qType) (rho : Density ((r, t) :: L))
    : Density L := @discard (eval_qtype t) (eval_qtype (layout_type L)) rho.

Lemma release_allocate L r t rho : @release L r t (@allocate L r t rho) = rho.
Proof.
exact: discard_addzero.
Qed.

Definition alloc r t (s : QStore) : option QStore :=
  let: existT L rho := s in
  if has (fun entry => root_eqb r entry.1) L then None
  else Some (existT Density ((r, t) :: L) (@allocate L r t rho)).

Definition weight (s : QStore) : hermitian.C := let: existT L rho := s in \Tr rho.

Definition scale_store (a : hermitian.C) (s : QStore) : QStore :=
  let: existT L rho := s in existT Density L (a *: rho).

Fixpoint layout_eqb (a b : Layout) : bool :=
  match a, b with
  | [::], [::] => true
  | (r, t) :: xs, (r', t') :: ys => root_eqb r r' && (t == t') && layout_eqb xs ys
  | _, _ => false
  end.

Fixpoint close_prefix (parent current : Layout) : Density current -> option QStore :=
  if layout_eqb parent current then fun rho => Some (existT Density current rho)
  else match current as L return Density L -> option QStore with
    | [::] => fun _ => None
    | (r, t) :: L => fun rho => @close_prefix parent L (@release L r t rho)
    end.

Definition release_to parent (s : QStore) :=
  let: existT L rho := s in @close_prefix parent L rho.

(* Basis coordinates of a register in the complete live layout. A write
   replaces its selected coordinates and leaves every other coordinate alone. *)
Definition Basis := eval_qtype.

Record Coordinates (ctx part : qType) := {
  read_basis : Basis ctx -> Basis part;
  write_basis : Basis ctx -> Basis part -> Basis ctx
}.

Arguments read_basis {ctx part} _ _.
Arguments write_basis {ctx part} _ _ _.

Definition identity_coords t : Coordinates t t :=
  {| read_basis x := x; write_basis x y := y |}.

Definition left_coords a b : Coordinates (qreg.QPair a b) a.
Proof.
exact: (@Build_Coordinates (qreg.QPair a b) a fst (fun x y => (y, x.2))).
Defined.

Definition right_coords a b : Coordinates (qreg.QPair a b) b.
Proof.
exact: (@Build_Coordinates (qreg.QPair a b) b snd (fun x y => (x.1, y))).
Defined.

Definition compose_coords {w a b} (p : Coordinates w a) (q : Coordinates a b) :
    Coordinates w b :=
  {| read_basis x := read_basis q (read_basis p x);
    write_basis x y := write_basis p x (write_basis q (read_basis p x) y) |}.

Definition pair_coords {w a b} (p : Coordinates w a) (q : Coordinates w b) :
    Coordinates w (qreg.QPair a b).
Proof.
exact: (@Build_Coordinates w (qreg.QPair a b)
  (fun x => (read_basis p x, read_basis q x))
  (fun x y => write_basis q (write_basis p x y.1) y.2)).
Defined.

(* These finite basis identities characterize a subsystem and its untouched
   complement. Pairing two arbitrary coordinate maps requires their writes to
   be compatible. The physical representation checks the composed map once. *)
Definition coordinates_ok {w t} (p : Coordinates w t) :=
  [&& [forall x, forall y, read_basis p (write_basis p x y) == y],
    [forall x, write_basis p x (read_basis p x) == x] &
    [forall x, forall y, forall z,
      write_basis p (write_basis p x y) z == write_basis p x z]].

Lemma identity_coords_ok t : coordinates_ok (identity_coords t).
Proof.
by apply/and3P; split; repeat apply/forallP=> ?; apply/eqP.
Qed.

Lemma left_coords_ok a b : coordinates_ok (left_coords a b).
Proof.
apply/and3P; split; apply/forallP=> [[x y]] //=; repeat apply/forallP=> ?;
  apply/eqP; reflexivity.
Qed.

Lemma right_coords_ok a b : coordinates_ok (right_coords a b).
Proof.
apply/and3P; split; apply/forallP=> [[x y]] //=; repeat apply/forallP=> ?;
  apply/eqP; reflexivity.
Qed.

Lemma compose_coords_ok w a b (p : Coordinates w a) (q : Coordinates a b) :
  coordinates_ok p -> coordinates_ok q -> coordinates_ok (compose_coords p q).
Proof.
move=> /and3P [/forallP pr /forallP pw /forallP pp]
  /and3P [/forallP qr /forallP qw /forallP qq].
have rp x y := eqP (forallP (pr x) y).
have rq x y := eqP (forallP (qr x) y).
have wp x y z := eqP (forallP (forallP (pp x) y) z).
have wq x y z := eqP (forallP (forallP (qq x) y) z).
apply/and3P; split; apply/forallP=> x /=.
- by apply/forallP=> y; rewrite rp rq.
- by rewrite (eqP (qw _)) (eqP (pw _)).
- by apply/forallP=> y; apply/forallP=> z; rewrite rp wp wq.
Qed.

Definition Located w := { t : qType & Coordinates w t }.

Definition descend {w a} (p : Coordinates w a) (q : option (Located a)) :
    option (Located w) :=
  if q is Some (existT b c) then Some (existT _ b (compose_coords p c)) else None.

Fixpoint at_root (r : Root) (L : Layout) : option (Located (layout_type L)) :=
  match L as L' return option (Located (layout_type L')) with
  | [::] => None
  | (s, t) :: xs =>
    if root_eqb r s then Some (existT _ t (left_coords t (layout_type xs)))
    else descend (right_coords t (layout_type xs)) (at_root r xs)
  end.

Fixpoint at_path (path : seq.seq bool) (t : qType) : option (Located t) :=
  match path with
  | [::] => Some (existT _ t (identity_coords t))
  | side :: rest =>
    match t as z return option (Located z) with
    | qreg.QPair a b => if side then descend (right_coords a b) (at_path rest b)
      else descend (left_coords a b) (at_path rest a)
    | _ => None
    end
  end.

Fixpoint locate (v : View) L : option (Located (layout_type L)) :=
  match v with
  | VRegion (r, path) =>
    if at_root r L is Some (existT t p) then descend p (at_path path t) else None
  | VPair l r =>
    match locate l L, locate r L with
    | Some (existT a p), Some (existT b q) =>
      let pair := pair_coords p q in
      if coordinates_ok pair then Some (existT _ (qreg.QPair a b) pair) else None
    | _, _ => None
    end
  end.

Definition located_ok {w} (result : option (Located w)) :=
  if result is Some (existT _ p) then coordinates_ok p else true.

Lemma descend_ok w a (p : Coordinates w a) o :
  coordinates_ok p -> located_ok o -> located_ok (descend p o).
Proof.
by case: o=> [[t q]|] //=; apply: compose_coords_ok.
Qed.

Lemma at_root_ok r L : located_ok (at_root r L).
Proof.
elim: L=> [|[s t] L IH] //=; case: root_eqb; first exact: left_coords_ok.
exact: descend_ok (right_coords_ok _ _) IH.
Qed.

Lemma at_path_ok path t : located_ok (at_path path t).
Proof.
elim: path t=> [|b path IH] t /=; first exact: identity_coords_ok.
case: t=> // a c; case: b; apply: descend_ok; try exact: IH;
  first [exact: left_coords_ok | exact: right_coords_ok].
Qed.

Lemma locate_ok v L : located_ok (locate v L).
Proof.
case: v=> [[r path]|l r] /=.
- move: (at_root_ok r L); case: (at_root r L)=> [[t p]|] //= hp.
  exact: descend_ok hp (at_path_ok path t).
- case: (locate l L)=> [[a p]|] //; case: (locate r L)=> [[b q]|] //.
  by case E: coordinates_ok=> //=; rewrite E.
Qed.

Definition view_type (v : View) (s : QStore) : option qType :=
  if separatedb (regions v) then
    if locate v (projT1 s) is Some (existT t _) then Some t else None
  else None.

(* A local operator has a nonzero global entry only between configurations
   agreeing on the spectator systems. This works equally on entangled input. *)
Definition lift_operator {w t} (p : Coordinates w t) (K : 'End('Ht t)) :
    'End('Ht w) :=
  @mx2tf (eval_qtype w) (fun y x =>
    if y == write_basis p x (read_basis p y)
    then @tf2mx (eval_qtype t) K (read_basis p y) (read_basis p x)
    else 0).

Lemma lift_full t (K : 'End('Ht t)) : lift_operator (identity_coords t) K = K.
Proof.
apply/tf2mxP=> i j.
by rewrite /lift_operator mx2tfK /= eqxx.
Qed.

Lemma tensor_entry (T S : ihbFinType) (A : 'End('Hs T)) (B : 'End('Hs S))
    (x y : T * S) :
  tf2mx (tentf A B) x y = tf2mx A x.1 y.1 * tf2mx B x.2 y.2.
Proof.
by rewrite /tf2mx /tentf mx2hK mxE /idx_pair1 /idx_pair2
  !cast_ord_comp !cast_ord_id !enum_rankK.
Qed.

Lemma lift_left a b (K : 'End('Ht a)) :
  lift_operator (left_coords a b) K = tentf K (\1 : 'End('Ht b)).
Proof.
apply/tf2mxP=> [[i j] [k l]].
rewrite /lift_operator mx2tfK /= tensor_entry (@mx2tf1 (eval_qtype b))
  mx2tfK /funf_scale1 /= -pair_eqE /= eqxx /=.
by case: (j == l); rewrite /= ?mulr1 ?mulr0.
Qed.

Definition with_coords (t : qType) (v : View) (s : QStore)
    (action : forall w, Coordinates w t -> 'End('Ht w) -> 'End('Ht w)) :
    option QStore :=
  let: existT L rho := s in
  if separatedb (regions v) then
    if locate v L is Some (existT u p) then
      match @eqP qType u t with
      | ReflectT e => Some (existT Density L (action _ (eq_rect u (Coordinates _) p t e) rho))
      | ReflectF _ => None end
    else None
  else None.

Definition on_gate {t} v (U : 'FU('Ht t)) s :=
  @with_coords t v s (fun w p rho => formso (lift_operator p U) rho).

Definition on_measure {t o} v (M : 'QM(eval_qtype o;'Ht t)) (i : eval_qtype o) s :=
  @with_coords t v s (fun w p rho => formso (lift_operator p (M i)) rho).

Definition on_init {t} v (psi : 'NS('Ht t)) s :=
  @with_coords t v s (fun w p rho =>
    \sum_(i : eval_qtype t) formso (lift_operator p [> psi; t2tv i <]) rho).

Unset Implicit Arguments.
Local Open Scope list_scope.
Local Open Scope string_scope.

(* A route resolves only the outcomes of probabilistic commands and quantum
   measurements. Every deterministic command has exactly one route shape. *)
Inductive Route :=
| Atomic | OutcomeIndex (i : nat) | Nested (body : Route)
| ThenDo (first second : Route).

Fixpoint route_tree r : GenTree.tree nat :=
  match r with Atomic => GenTree.Leaf 0 | OutcomeIndex n => GenTree.Leaf (S n)
  | Nested a => GenTree.Node 0 [route_tree a]
  | ThenDo a b => GenTree.Node 1 [route_tree a; route_tree b] end.

Fixpoint read_tree (t : GenTree.tree nat) : Route :=
  match t with GenTree.Leaf 0 => Atomic | GenTree.Leaf (S n) => OutcomeIndex n
  | GenTree.Node 0 [a] => Nested (read_tree a)
  | GenTree.Node 1 [a; b] => ThenDo (read_tree a) (read_tree b) | _ => Atomic end.

Lemma route_treeK : cancel route_tree read_tree.
Proof.
by elim=> [|i|r /= ->|a /= -> b ->].
Qed.

HB.instance Definition _ := Equality.copy Route (can_type route_treeK).
HB.instance Definition _ := Choice.copy Route (can_type route_treeK).
HB.instance Definition _ := Countable.copy Route (can_type route_treeK).

(* Values in persistent storage and the current frame share one native-type
   universe. Keeping this relation here lets clients use ordinary inference. *)
Inductive Value : Type := Box : forall T : Type, T -> Value.

Definition Locals := list (Name * option Value).

Definition GlobalsStore := Name -> Name -> option Value.

Record State : Type := MkState {
  globals : GlobalsStore; locals : Locals; references : QEnv;
  heap : QStore; fresh_id : nat
}.

Arguments Box {T} _.

Definition as_type (T : Type) (v : Value) : option T :=
  match v with @Box A x =>
    match excluded_middle_informative (@eq Type A T) with
    | left e => Some (@eq_rect Type A (fun U : Type => U) x T e)
    | right _ => None end end.

Lemma as_type_box (T : Type) (x : T) : as_type T (Box x) = Some x.
Proof.
unfold as_type.
destruct (excluded_middle_informative (@eq Type T T)) as [e|h].
- replace e with (@Logic.eq_refl Type T) by apply proof_irrelevance.
  reflexivity.
- exfalso.
  apply h.
  reflexivity.
Qed.

Definition box_pair (a b : Value) : Value :=
  match a, b with @Box _ x, @Box _ y => Box (x, y) end.

Definition bind {A B} (o : option A) (f : A -> option B) :=
  match o with Some x => f x | None => None end.

Notation "'take' x '<-' a 'in' b" := (bind a (fun x => b))
  (at level 200, x name, a at level 100, b at level 200, right associativity).

Definition with_heap s h := MkState (globals s) (locals s) (references s) h (fresh_id s).

Definition with_locals s l := MkState (globals s) l (references s) (heap s) (fresh_id s).

Fixpoint slot (x : Name) (l : Locals) : option (option Value) :=
  match l with [] => None | (y, v) :: tail =>
    if String.eqb x y then Some v else slot x tail end.

Definition read_value o s x :=
  match slot x (locals s), o with
  | Some v, _ => v | None, Some m => globals s m x | _, _ => None end.

Fixpoint value_of o s (e : Expr) : option Value :=
  match e with
  | EVar x => read_value o s x
  | @ENative _ v => Some (Box v)
  | @EApply A B f a => take v <- value_of o s a in
    take x <- as_type A v in Some (Box (f x))
  | EPair a b => take v <- value_of o s a in
    take w <- value_of o s b in Some (box_pair v w)
  end.

Definition typed_value T o s e := take v <- value_of o s e in as_type T v.

Fixpoint values_of o s es :=
  match es with [] => Some [] | e :: rest =>
    take v <- value_of o s e in take vs <- values_of o s rest in Some (v :: vs) end.

Fixpoint bind_classical ds vs : option Locals :=
  match ds, vs with
  | [], [] => Some []
  | d :: rest, v :: tail => take x <- as_type (decl_type d) v in
    take frame <- bind_classical rest tail in Some ((decl_name d, Some (Box x)) :: frame)
  | _, _ => None end.

Fixpoint update_local x v (l : Locals) : Locals :=
  match l with [] => [] | (y, old) :: rest =>
    if String.eqb x y then (y, Some v) :: rest else (y, old) :: update_local x v rest end.

Definition store_value o s x v :=
  match slot x (locals s), o with
  | Some _, _ => Some (with_locals s (update_local x v (locals s)))
  | None, Some m => Some (MkState (fun k y =>
    if andb (String.eqb k m) (String.eqb y x) then Some v else globals s k y)
    (locals s) (references s) (heap s) (fresh_id s))
  | _, _ => None end.

Fixpoint write_value o dst v s : option State :=
  match dst with
  | PIgnore => Some s
  | PVar x => store_value o s x v
  | PPair A B a b => take pair <- as_type (A * B)%type v in
    take middle <- write_value o a (Box (fst pair)) s in
    write_value o b (Box (snd pair)) middle
  end.

Definition declare_value d (initial : option Expr) o s :=
  match slot (decl_name d) (locals s) with
  | Some _ => None
  | None => let add v := Some (with_locals s ((decl_name d, v) :: locals s)) in
    match initial with None => add None | Some e =>
      take x <- typed_value (decl_type d) o s e in add (Some (Box x)) end
  end.

(* A scope owns precisely the roots allocated above its entry layout.
   The caller's physical registers remain on that layout, including borrowed
   arguments visible under different names inside the callee. *)
Definition scope_exit before after : option State :=
  take h <- release_to (projT1 (heap before)) (heap after) in
  Some (MkState (globals after)
    (List.filter (fun kv => match slot (fst kv) (locals before) with
      | Some _ => true | None => false end) (locals after))
    (references before) h (fresh_id after)).

Definition enter_proc p args views s :=
  if andb (separatedb (all_regions views))
    (List.forallb (fun dv => match view_type (snd dv) (heap s) with
      | Some t => qreg.qType_eq_op (qdecl_type (fst dv)) t | None => false end)
      (List.combine (proc_qparameters p) views)) then
  take l <- bind_classical (proc_parameters p) args in
  take env <- bind_qargs (proc_qparameters p) views in
  let global := global_qenv (owner_name p) (fieldsQ p) in
  Some (MkState (globals s) l (merge_qenv env global) (heap s) (fresh_id s)) else None.

Definition return_to before after :=
  take h <- release_to (projT1 (heap before)) (heap after) in
  Some (MkState (globals after) (locals before) (references before) h (fresh_id after)).

Definition fresh_quantum d s :=
  match references s (qdecl_name d) with
  | Some _ => None | None =>
    let r := LocalRoot (fresh_id s) in
    take h <- alloc r (qdecl_type d) (heap s) in
    Some (MkState (globals s) (locals s)
      (put_qenv (references s) (qdecl_name d) (VRegion (r, []))) h (S (fresh_id s)))
  end.

Definition single_view s r :=
  match checked_registers (references s) [r] with
  | Some [v] => Some v | _ => None end.

(* The expression contains a standard normalized distribution. Natural-number
   branch codes enumerate only its nonzero support inside the semantics. *)
Definition sample_index (T : Type) o dst e i s :=
  take d <- typed_value (Distribution T) o s e in
  take x <- sample_outcome d i in
  write_value o dst (Box x) (with_heap s
    (scale_store (sample_weight d i) (heap s))).

Lemma native_distribution_branch (T : Type) (d : Distribution T) o dst i s :
  sample_index T o dst (ENative d) i s =
  bind (sample_outcome d i) (fun x =>
    write_value o dst (Box x) (with_heap s
      (scale_store (sample_weight d i) (heap s)))).
Proof.
unfold sample_index, typed_value; cbn [value_of bind].
by rewrite as_type_box.
Qed.

Definition init_view o r e s :=
  take v <- single_view s r in take t <- view_type v (heap s) in
  take phi <- typed_value (Ket t) o s e in take h <- @on_init t v phi (heap s) in
  Some (with_heap s h).

Definition apply_view o r e s :=
  take v <- single_view s r in take t <- view_type v (heap s) in
  take U <- typed_value (Gate t) o s e in take h <- @on_gate t v U (heap s) in
  Some (with_heap s h).

Definition measure_index o out dst e r i s :=
  take v <- single_view s r in take t <- view_type v (heap s) in
  take M <- typed_value (Instrument out t) o s e in
  take x <- List.nth_error (enum (eval_qtype out)) i in
  take h <- @on_measure t out v M x (heap s) in write_value o dst (Box x) (with_heap s h).

Fixpoint eval_route (route : Route) o (c : Cmd) s {struct route} : option State :=
  match route, c with
  | Atomic, CSkip => Some s
  | Atomic, CDeclare d e => declare_value d e o s
  | Atomic, CAssign dst e => take v <- value_of o s e in write_value o dst v s
  | OutcomeIndex i, CSample T dst e => sample_index T o dst e i s
  | Atomic, CQuantumDeclare d => fresh_quantum d s
  | Atomic, CQuantumInit r e => init_view o r e s
  | Atomic, CQuantumApply e r => apply_view o r e s
  | OutcomeIndex i, CMeasure out dst e r => measure_index o out dst e r i s
  | ThenDo a b, CSeq c1 c2 => take mid <- eval_route a o c1 s in eval_route b o c2 mid
  | Nested a, CBlock body => take done <- eval_route a o body s in scope_exit s done
  | Nested a, CIf e yes no => take b <- typed_value bool o s e in
    take done <- eval_route a o (if b then yes else no) s in scope_exit s done
  | Atomic, CWhile e body => take b <- typed_value bool o s e in if b then None else Some s
  | ThenDo a b, CWhile e body => take test <- typed_value bool o s e in if test then
    take done <- eval_route a o body s in take mid <- scope_exit s done in
    eval_route b o c mid else None
  | Nested a, CCall dst p es rs =>
    take args <- values_of o s es in take views <- checked_registers (references s) rs in
    take start <- enter_proc p args views s in
    take done <- eval_route a (owner_name p) (proc_body p) start in
    take x <- typed_value (proc_result p) (owner_name p) done (proc_return p) in
    take returned <- return_to s done in write_value o dst (Box x) returned
  | _, _ => None end.

Definition run_proc route p args views s : option (State * Value) :=
  take start <- enter_proc p args views s in
  take done <- eval_route route (owner_name p) (proc_body p) start in
  take x <- typed_value (proc_result p) (owner_name p) done (proc_return p) in
  take returned <- return_to s done in Some (returned, Box x).

(* Operator weights carry both the classical draw probabilities and Born
   probabilities. Aborts and infinite executions have no completed route. *)
Definition route_sum {T : Type} (run : Route -> option T) (observe : T -> hermitian.C) :=
  sum (fun route => match run route with Some result => observe result | None => 0 end).

Definition command_probability o c s (event : GlobalsStore -> Locals -> bool) : hermitian.C :=
  route_sum (fun r => eval_route r o c s)
    (fun t => if event (globals t) (locals t) then weight (heap t) else 0).

Definition procedure_probability p args views s (event : Value -> bool) :=
  route_sum (fun r => run_proc r p args views s)
    (fun result => if event (snd result) then weight (heap (fst result)) else 0).

(* Parameter applications may share an owner. Each global root is installed
   once. Shared declarations must agree on the type of that root. *)
Definition install_global (owner : Name) (d : QDecl) (h : QStore) :=
  let root := GlobalRoot owner (qdecl_name d) in
  match view_type (VRegion (root, [])) h with
  | Some t => if qreg.qType_eq_op t (qdecl_type d) then Some h else None
  | None => alloc root (qdecl_type d) h
  end.

Fixpoint install_all {T} (install : T -> QStore -> option QStore)
    (items : list T) (h : QStore) :=
  match items with [] => Some h | x :: tail =>
    take next <- install x h in install_all install tail next end.

Definition declared_value_ok (g : GlobalsStore) (owner : Name) (d : VarDecl) : bool :=
  match g owner (decl_name d) with
  | None => true
  | Some v => match as_type (decl_type d) v with Some _ => true | None => false end
  end.

(* The finite layout is the actual initial physical state. Declarations and
   shared-state compatibility are checked against recovered actual modules,
   separately from allocating these zero-initialised global roots. *)
Definition install_initial (rt : Root * qreg.qType) (h : QStore) :=
  match rt with
  | (GlobalRoot owner x, t) => alloc (GlobalRoot owner x) t h
  | (LocalRoot _, _) => None
  end.

Definition initial_state (g : GlobalsStore) (L : Layout) :=
  take h <- install_all install_initial L empty_store in
    Some (MkState g [] empty_qenv h 0%nat).

Definition closed_probability p g L event :=
  match initial_state g L with
  | Some start => procedure_probability p [] [] start event
  | None => 0 end.

Definition density_at (L : Layout) (h : QStore) : Density L :=
  match h with @existT _ _ L' rho =>
    match excluded_middle_informative (L' = L) with
    | left e => eq_rect L' Density rho L e | right _ => 0 end end.

Definition procedure_density p args views s (event : Value -> bool) (L : Layout) :=
  let branch (r : Route) : Density L :=
    match run_proc r p args views s with
    | Some (final, result) => if event result then density_at L (heap final) else 0
    | None => 0 end in
  sum branch.

Lemma while_true_no_completion route o body s :
  eval_route route o (CWhile (ebool true) body) s = None.
Proof.
elim: route o body s => [|i|r IH|a IH b IHb] o c s //=.
all: have E : typed_value bool o s (ebool true) = Some true by apply: as_type_box.
all: rewrite E /=.
- by [].
- by case: (eval_route a o c s) => [u|] //=; case: (scope_exit s u) => [z|] //=.
Qed.

(* Finite executions are derivations of the command rules. Route indices
   identify probabilistic branches without counting proof objects. *)
Module Operational.
Inductive Derives :
    option Name -> Route -> Cmd -> State -> State -> Prop :=
| StepSkip o s : Derives o Atomic CSkip s s
| StepDeclare o d e s t : declare_value d e o s = Some t ->
  Derives o Atomic (CDeclare d e) s t
| StepAssign o dst e s t v : value_of o s e = Some v ->
  write_value o dst v s = Some t ->
  Derives o Atomic (CAssign dst e) s t
| StepSample o T dst e i s t : sample_index T o dst e i s = Some t ->
  Derives o (OutcomeIndex i) (CSample T dst e) s t
| StepQuantumDeclare o d s t : fresh_quantum d s = Some t ->
  Derives o Atomic (CQuantumDeclare d) s t
| StepInitialize o q e s t : init_view o q e s = Some t ->
  Derives o Atomic (CQuantumInit q e) s t
| StepUnitary o e q s t : apply_view o q e s = Some t ->
  Derives o Atomic (CQuantumApply e q) s t
| StepMeasure o out dst e q i s t : measure_index o out dst e q i s = Some t ->
  Derives o (OutcomeIndex i) (CMeasure out dst e q) s t
| StepSequence o a b c d s mid t :
  Derives o a c s mid -> Derives o b d mid t ->
  Derives o (ThenDo a b) (CSeq c d) s t
| StepBlock o r body s done t : Derives o r body s done ->
  scope_exit s done = Some t ->
  Derives o (Nested r) (CBlock body) s t
| StepIfTrue o r e yes no s done t : typed_value bool o s e = Some true ->
  Derives o r yes s done -> scope_exit s done = Some t ->
  Derives o (Nested r) (CIf e yes no) s t
| StepIfFalse o r e yes no s done t : typed_value bool o s e = Some false ->
  Derives o r no s done -> scope_exit s done = Some t ->
  Derives o (Nested r) (CIf e yes no) s t
| StepWhileStop o e body s : typed_value bool o s e = Some false ->
  Derives o Atomic (CWhile e body) s s
| StepWhileMore o a b e body s done mid t :
  typed_value bool o s e = Some true ->
  Derives o a body s done -> scope_exit s done = Some mid ->
  Derives o b (CWhile e body) mid t ->
  Derives o (ThenDo a b) (CWhile e body) s t
| StepCall o r dst p es rs s args views start done (x : proc_result p) returned t :
  values_of o s es = Some args -> checked_registers (references s) rs = Some views ->
  enter_proc p args views s = Some start ->
  Derives (owner_name p) r (proc_body p) start done ->
  typed_value (proc_result p) (owner_name p) done (proc_return p) = Some x ->
  return_to s done = Some returned -> write_value o dst (Box x) returned = Some t ->
  Derives o (Nested r) (CCall dst p es rs) s t.

Theorem derives_sound o r c s t :
  Derives o r c s t -> eval_route r o c s = Some t.
Proof.
intro H; induction H; cbn [eval_route].
all: repeat first [progress cbn [bind] |
  match goal with E : ?a = Some ?b |- context[?a] => rewrite E end].
all: reflexivity.
Qed.

Theorem derives_complete r o c s t :
  eval_route r o c s = Some t -> Derives o r c s t.
Proof.
revert o c s t.
induction r as [|i|r IH|a IHa b IHb]; intros o c s t H;
  destruct c as [| |c1 c2|body|d e|dst e|T dst e|e yes no|e body|
    dst p es rs|d|q e|e q|out dst e q]; cbn [eval_route] in H; try discriminate.
- inversion H; subst; constructor.
- now apply StepDeclare.
- destruct (value_of o s e) as [v|] eqn:E; cbn [bind] in H; try discriminate.
  eapply StepAssign; eassumption.
- destruct (typed_value bool o s e) as [[|]|] eqn:E;
    cbn [bind] in H; try discriminate.
  inversion H; subst; now apply StepWhileStop.
- now apply StepQuantumDeclare.
- now apply StepInitialize.
- now apply StepUnitary.
- now apply StepSample.
- now apply StepMeasure.
- destruct (eval_route r o body s) as [done|] eqn:E;
    cbn [bind] in H; try discriminate.
  eapply StepBlock; [apply IH; exact E|exact H].
- destruct (typed_value bool o s e) as [[|]|] eqn:E;
    cbn [bind] in H; try discriminate.
  + destruct (eval_route r o yes s) as [done|] eqn:R;
      cbn [bind] in H; try discriminate.
    eapply StepIfTrue; [exact E|apply IH; exact R|exact H].
  + destruct (eval_route r o no s) as [done|] eqn:R;
      cbn [bind] in H; try discriminate.
    eapply StepIfFalse; [exact E|apply IH; exact R|exact H].
- destruct (values_of o s es) as [args|] eqn:A; cbn [bind] in H; try discriminate.
  destruct (checked_registers (references s) rs) as [views|] eqn:V;
    cbn [bind] in H; try discriminate.
  destruct (enter_proc p args views s) as [start|] eqn:S;
    cbn [bind] in H; try discriminate.
  destruct (eval_route r (owner_name p) (proc_body p) start) as [done|] eqn:D;
    cbn [bind] in H; try discriminate.
  destruct (typed_value (proc_result p) (owner_name p) done (proc_return p)) as [x|] eqn:X;
    cbn [bind] in H; try discriminate.
  destruct (return_to s done) as [returned|] eqn:R;
    cbn [bind] in H; try discriminate.
  eapply StepCall; [exact A|exact V|exact S|apply IH; exact D|exact X|exact R|exact H].
- destruct (eval_route a o c1 s) as [mid|] eqn:E;
    cbn [bind] in H; try discriminate.
  eapply StepSequence; [apply IHa; exact E|apply IHb; exact H].
- destruct (typed_value bool o s e) as [[|]|] eqn:E;
    cbn [bind] in H; try discriminate.
  destruct (eval_route a o body s) as [done|] eqn:D;
    cbn [bind] in H; try discriminate.
  destruct (scope_exit s done) as [mid|] eqn:M;
    cbn [bind] in H; try discriminate.
  eapply StepWhileMore; [exact E|apply IHa; exact D|exact M|apply IHb; exact H].
Qed.

Theorem derives_iff o r c s t :
  Derives o r c s t <-> eval_route r o c s = Some t.
Proof.
split; [apply derives_sound|apply derives_complete].
Qed.

Theorem branch_deterministic o r c s t u :
  Derives o r c s t -> Derives o r c s u -> t = u.
Proof.
intros H K; apply derives_sound in H; apply derives_sound in K; congruence.
Qed.

Definition Executes o c s t := exists r, Derives o r c s t.

Theorem executes_iff o c s t :
  Executes o c s t <-> exists r, eval_route r o c s = Some t.
Proof.
split; intros [r H]; exists r; [now apply derives_sound|now apply derives_complete].
Qed.

Inductive Procedure (r : Route) (p : Proc)
  (args : list Value) (views : list View) (s : State) : State -> Value -> Prop :=
| ProcedureDone start done (x : proc_result p) returned :
  enter_proc p args views s = Some start ->
  Derives (owner_name p) r (proc_body p) start done ->
  typed_value (proc_result p) (owner_name p) done (proc_return p) = Some x ->
  return_to s done = Some returned ->
  Procedure r p args views s returned (Box x).

Theorem procedure_sound r p args views s t v :
  Procedure r p args views s t v -> run_proc r p args views s = Some (t, v).
Proof.
intro H; destruct H; unfold run_proc; rewrite H; cbn [bind].
rewrite (derives_sound _ _ _ _ _ H0); cbn [bind].
rewrite H1; cbn [bind]; now rewrite H2.
Qed.

Theorem procedure_complete r p args views s t v :
  run_proc r p args views s = Some (t, v) -> Procedure r p args views s t v.
Proof.
unfold run_proc.
destruct (enter_proc p args views s) as [start|] eqn:S; cbn [bind]; try discriminate.
destruct (eval_route r (owner_name p) (proc_body p) start) as [done|] eqn:D;
  cbn [bind]; try discriminate.
destruct (typed_value (proc_result p) (owner_name p) done (proc_return p)) as [x|] eqn:X;
  cbn [bind]; try discriminate.
destruct (return_to s done) as [returned|] eqn:R; cbn [bind]; try discriminate.
intro E; inversion E; subst.
eapply ProcedureDone; [exact S|apply derives_complete; exact D|exact X|exact R].
Qed.

Theorem procedure_iff r p args views s t v :
  Procedure r p args views s t v <-> run_proc r p args views s = Some (t, v).
Proof.
split; [apply procedure_sound|apply procedure_complete].
Qed.

Definition ProcExec p args views s t v := exists r, Procedure r p args views s t v.

Theorem proc_exec_iff p args views s t v :
  ProcExec p args views s t v <-> exists r, run_proc r p args views s = Some (t, v).
Proof.
split; intros [r H]; exists r; [now apply procedure_sound|now apply procedure_complete].
Qed.

End Operational.

Set Implicit Arguments.
Set Strict Implicit.
Local Close Scope list_scope.
Local Close Scope string_scope.

Definition observed {A : Type} (f : A -> hermitian.C) (result : option A) :=
  if result is Some x then f x else 0.

Lemma equal_branch_sums {A B : Type} (a : Route -> option A) (b : Route -> option B)
    (f : A -> hermitian.C) (g : B -> hermitian.C) :
  (forall r, observed f (a r) = observed g (b r)) -> route_sum a f = route_sum b g.
Proof.
exact: cqstate.eq_sum.
Qed.

Lemma single_route_sum {A : Type} (r : Route) (a : Route -> option A) f :
  (forall j, j <> r -> a j = None) -> route_sum a f = observed f (a r).
Proof.
move=> only.
rewrite /route_sum -[RHS](@cqstate.sunit_sum _ _ r).
apply: cqstate.eq_sum=> j.
rewrite /cqstate.sunit_def.
by case: eqP=> [->|ne]; [case: (a r)|rewrite only].
Qed.

Lemma pair_target_branch o A B p q (a : A) (b : B) s :
  write_value o (PPair A B p q) (Box (a, b)) s =
  bind (write_value o p (Box a) s) (write_value o q (Box b)).
Proof.
by cbn [write_value]; rewrite as_type_box.
Qed.

Lemma sample_then_route T (d : Distribution T) o dst i c r s :
  eval_route (ThenDo (OutcomeIndex i) r) o (CSeq (CSample T dst (ENative d)) c) s =
  bind (bind (sample_outcome d i) (fun x =>
    write_value o dst (Box x) (with_heap s
      (scale_store (sample_weight d i) (heap s)))))
    (eval_route r o c).
Proof.
by cbn [eval_route]; rewrite native_distribution_branch.
Qed.

Definition sample_route (ij : nat * Route) := ThenDo (OutcomeIndex ij.1) ij.2.

Definition read_sample_route r :=
  if r is ThenDo (OutcomeIndex i) j then Some (i, j) else None.

Lemma sample_routeK : pcancel sample_route read_sample_route.
Proof.
by case.
Qed.

Lemma read_sample_routeK : ocancel read_sample_route sample_route.
Proof.
by case=> [|i|a|[|i|a|a b] z].
Qed.

Section SampleSequence.
Variables (T : Type) (d : Distribution T) (o : option Name) (dst : Pattern)
  (c : Cmd) (s : State) (f : State -> hermitian.C).

Let start i := bind (sample_outcome d i) (fun x =>
  write_value o dst (Box x) (with_heap s
    (scale_store (sample_weight d i) (heap s)))).

Let branch (ij : nat * Route) := observed f (bind (start ij.1) (eval_route ij.2 o c)).

Lemma sample_then_expectation : summable branch ->
  route_sum (fun r => eval_route r o (CSeq (CSample T dst (ENative d)) c) s) f =
  sum branch.
Proof.
pose out r := observed f (eval_route r o (CSeq (CSample T dst (ENative d)) c) s).
have E : (out \o sample_route)%FUN = branch.
  apply: funext=> [[i r]]; rewrite /out /sample_route /branch /start /=.
  by rewrite native_distribution_branch.
move=> H; change (sum out = sum branch); rewrite -E in H *.
apply: (cqstate.sum_reindex sample_routeK read_sample_routeK) => //.
by case=> [|i|r|[|i|r|a b] z] //=.
Qed.

End SampleSequence.

(* Physical heap operations as genuine, possibly dimension-changing CP maps. *)
Module QuantumChannels.
Section TensorMaps.
Variables A B : ihbFinType.

Local Notation HA := ('Hs A).
Local Notation HB' := ('Hs B).
Local Notation HAB := ('Hs (A * B)%type).

Definition inject (a : HA) : 'Hom(HB', HAB) := vector.linfun (@tentv A B a).

Lemma injectE a x : inject a x = tentv a x.
Proof.
by rewrite /inject lfunE.
Qed.

Definition prepare : 'CP(HB', HAB) := (CPMap.clone _ _ (formso (inject (t2tv (witness A)))) _).

Lemma prepareE rho : prepare rho = @addzero A B rho.
Proof.
rewrite [rho](onb_lfun2id hermeb) /prepare /addzero !linear_sum /=.
apply: eq_bigr=> i _.
rewrite !linear_sum /=; apply: eq_bigr=> j _.
by rewrite !linearZ /= formsoE outp_compr outp_compl adjfK !injectE tenf_out.
Qed.

Definition traceout : 'CP(HAB, HB') :=
  (CPMap.clone _ _ (krausso (fun i : 'I_(dim HA) => (inject (hermeb i))^A)) _).

Lemma inject_adjoint a b x : (inject a)^A (tentv b x) = [<a; b>] *: x.
Proof.
apply/intro_dotl=> y.
by rewrite adj_dotEr injectE tentv_dot dotpZr.
Qed.

Lemma traceoutE rho : traceout rho = @discard A B rho.
Proof.
apply: (@ptracef1_outp_uniqueP HA HB' HB' (product_space A B) (product_space A B)
  (fun X => traceout X)).
- exact: superop_is_linear.
- move=> a b x y; rewrite /traceout kraussoE.
  under eq_bigr do rewrite outp_compr outp_compl adjfK !inject_adjoint outpZl outpZr scalerA.
  rewrite -scaler_suml; congr (_ *: _).
  rewrite {2}[b](onb_vec hermeb) linear_sum /=.
  apply: eq_bigr=> i _.
  by rewrite dotpZr conj_dotp mulrC.
Qed.

Lemma prepare_trace rho : \Tr (prepare rho) = \Tr rho.
Proof.
by rewrite prepareE -(@trace_discard A B) discard_addzero.
Qed.

Lemma traceout_trace rho : \Tr (traceout rho) = \Tr rho.
Proof.
by rewrite traceoutE trace_discard.
Qed.

Lemma prepare_tp : (prepare : 'SO(HB', HAB)) \is tpmap.
Proof.
apply/tpmapP; exact: prepare_trace.
Qed.

Lemma traceout_tp : (traceout : 'SO(HAB, HB')) \is tpmap.
Proof.
apply/tpmapP; exact: traceout_trace.
Qed.

Lemma prepare_positive rho : rho \is psdlf -> @addzero A B rho \is psdlf.
Proof.
rewrite -prepareE; exact: cp_psdP.
Qed.

Lemma traceout_positive rho : rho \is psdlf -> @discard A B rho \is psdlf.
Proof.
rewrite -traceoutE; exact: cp_psdP.
Qed.

Lemma release_prepare rho : traceout (prepare rho) = rho.
Proof.
by rewrite traceoutE prepareE discard_addzero.
Qed.
End TensorMaps.

Definition Space L := 'Ht (layout_type L).

Definition HeapChannel (L : Layout) := option {M : Layout & 'CP(Space L, Space M)}.

Definition apply_channel {L} (rho : Density L) (channel : HeapChannel L) : option QStore :=
  if channel is Some (existT M E) then Some (existT Density M (E rho)) else None.

Definition identity_channel L : HeapChannel L := Some (existT _ L (CPMap.clone _ _ (\:1) _)).

Definition precede {L M} (E : 'CP(Space L, Space M)) (tail : HeapChannel M) : HeapChannel L :=
  if tail is Some (existT N F) then Some (existT _ N (CPMap.clone _ _ (F :o E) _)) else None.

Lemma precedeE L M (E : 'CP(Space L, Space M)) tail rho :
  apply_channel rho (precede E tail) = apply_channel (E rho) tail.
Proof.
by case: tail=> [[N F]|] //=; rewrite comp_soE.
Qed.

Lemma identity_channelE L (rho : Density L) :
  apply_channel rho (identity_channel L) = Some (existT Density L rho).
Proof.
by rewrite /apply_channel /identity_channel id_soE.
Qed.

Definition allocation_channel L (r : Root) (t : qType) : 'CP(Space L, Space ((r, t) :: L)) :=
  prepare (eval_qtype t) (eval_qtype (layout_type L)).

Definition release_channel L (r : Root) (t : qType) : 'CP(Space ((r, t) :: L), Space L) :=
  traceout (eval_qtype t) (eval_qtype (layout_type L)).

Lemma allocation_channelE L r t rho : allocation_channel L r t rho = @allocate L r t rho.
Proof.
exact: prepareE.
Qed.

Lemma release_channelE L r t rho : release_channel L r t rho = @release L r t rho.
Proof.
exact: traceoutE.
Qed.

Definition alloc_channel r t L : HeapChannel L :=
  if has (fun entry => root_eqb r entry.1) L then None
  else Some (existT _ ((r, t) :: L) (allocation_channel L r t)).

Lemma alloc_channelE r t L (rho : Density L) :
  apply_channel rho (alloc_channel r t L) = alloc r t (existT Density L rho).
Proof.
by rewrite /alloc_channel /alloc; case: has=> //=; rewrite allocation_channelE.
Qed.

Fixpoint close_channel parent current : HeapChannel current :=
  if layout_eqb parent current then identity_channel current
  else match current as L return HeapChannel L with
    | [::] => None
    | (r, t) :: L => precede (release_channel L r t) (close_channel parent L)
    end.

Lemma close_channelE parent L (rho : Density L) :
  apply_channel rho (close_channel parent L) = @close_prefix parent L rho.
Proof.
elim: L rho=> [|[r t] L IH] rho /=; case: layout_eqb=> //.
- exact: identity_channelE.
- exact: identity_channelE.
- by rewrite precedeE release_channelE IH.
Qed.

Definition with_coords_channel t v L
    (action : forall w, Coordinates w t -> 'CP('Ht w)) : HeapChannel L :=
  if separatedb (regions v) then
    if locate v L is Some (existT u p) then
      match @eqP qType u t with
      | ReflectT e => Some (existT _ L (action _ (eq_rect u (Coordinates _) p t e)))
      | ReflectF _ => None end
    else None
  else None.

Lemma with_coords_channelE t v L action (rho : Density L) :
  apply_channel rho (@with_coords_channel t v L action) =
  @with_coords t v (existT Density L rho) (fun w p x => action w p x).
Proof.
rewrite /with_coords_channel /with_coords; case: separatedb=> //.
case: locate=> [[u p]|] //; by case: eqP.
Qed.

Definition gate_channel {t} v (U : 'FU('Ht t)) L :=
  @with_coords_channel t v L (fun w p => (CPMap.clone _ _ (formso (lift_operator p U)) _)).

Definition measure_channel {t o} v (M : 'QM(eval_qtype o;'Ht t)) (i : eval_qtype o) L :=
  @with_coords_channel t v L (fun w p => (CPMap.clone _ _ (formso (lift_operator p (M i))) _)).

Definition init_channel {t} v (psi : 'NS('Ht t)) L :=
  @with_coords_channel t v L (fun w p =>
    (CPMap.clone _ _ (krausso (fun i : eval_qtype t => lift_operator p [>psi; t2tv i<])) _)).

Lemma gate_channelE t v (U : 'FU('Ht t)) L (rho : Density L) :
  apply_channel rho (gate_channel v U L) = on_gate v U (existT Density L rho).
Proof.
exact: with_coords_channelE.
Qed.

Lemma measure_channelE t o v (M : 'QM(eval_qtype o;'Ht t)) i L (rho : Density L) :
  apply_channel rho (measure_channel v M i L) = on_measure v M i (existT Density L rho).
Proof.
exact: with_coords_channelE.
Qed.

Lemma init_channelE t v (psi : 'NS('Ht t)) L (rho : Density L) :
  apply_channel rho (init_channel v psi L) = on_init v psi (existT Density L rho).
Proof.
rewrite /init_channel with_coords_channelE /on_init /with_coords.
case: separatedb=> //; case: locate=> [[u p]|] //; case: eqP=> // e.
congr (Some (existT Density L _)).
rewrite kraussoE; apply: eq_bigr=> i _.
by rewrite formsoE.
Qed.

Lemma channel_linear L M (E : 'CP(Space L, Space M)) : linear E.
Proof.
exact: superop_is_linear.
Qed.

Lemma channel_positive L M (E : 'CP(Space L, Space M)) (rho : Density L) :
  rho \is psdlf -> E rho \is psdlf.
Proof.
exact: cp_psdP.
Qed.

Lemma apply_channel_positive L (rho : Density L) channel h :
  apply_channel rho channel = Some h -> rho \is psdlf ->
  let: existT M sigma := h in sigma \is psdlf.
Proof.
case: channel=> [[M E]|] //=; move=> [ <-].
exact: cp_psdP.
Qed.

End QuantumChannels.

(* A valid finite basis lens preserves the operator algebra. *)
Module CoordinateChannels.
Section Lens.
Variables (w t : qType) (p : Coordinates w t).
Hypothesis valid : coordinates_ok p.

Lemma read_write x y : read_basis p (write_basis p x y) = y.
Proof.
move: valid=> /and3P [/forallP h _ _]; exact: (eqP (forallP (h x) y)).
Qed.

Lemma write_read x : write_basis p x (read_basis p x) = x.
Proof.
move: valid=> /and3P [_ /forallP h _]; exact: (eqP (h x)).
Qed.

Lemma overwrite x y z : write_basis p (write_basis p x y) z = write_basis p x z.
Proof.
move: valid=> /and3P [_ _ /forallP h]; exact: (eqP (forallP (forallP (h x) y) z)).
Qed.

Lemma same_sym x y :
  (x == write_basis p y (read_basis p x)) = (y == write_basis p x (read_basis p y)).
Proof.
apply/idP/idP=> /eqP E; apply/eqP; rewrite E overwrite write_read; reflexivity.
Qed.

Lemma lift_identity : lift_operator p (\1 : 'End('Ht t)) = \1.
Proof.
apply/tf2mxP=> x y; rewrite /lift_operator mx2tfK !mx2tf1 !mx2tfK /funf_scale1.
case: eqP=> [E|NE].
- have H : (read_basis p x == read_basis p y) = (x == y).
    apply/idP/idP=> /eqP H; apply/eqP.
    + by rewrite E H write_read.
    + by rewrite H.
  by rewrite H.
- have -> : (x == y) = false.
    apply/negP=> /eqP E; apply: NE; by rewrite E write_read.
  by [].
Qed.

Lemma lift_adjoint (K : 'End('Ht t)) : (lift_operator p K)^A = lift_operator p K^A.
Proof.
have EK a b : tf2mx K^A a b = (tf2mx K b a)^*.
  by rewrite -[K]tf2mxK mx2tf_adj !mx2tfK /funf_adj.
apply/tf2mxP=> x y; rewrite /lift_operator mx2tf_adj !mx2tfK /funf_adj EK (same_sym y x).
by case: (x == write_basis p y (read_basis p x))=> /=; rewrite ?rmorph0.
Qed.

Lemma product_entry (K L : 'End('Ht t)) x y :
  tf2mx (K \o L) x y = \sum_z tf2mx K x z * tf2mx L z y.
Proof.
rewrite -[K]tf2mxK -[L]tf2mxK mx2tf_comp mx2tfK /funf_comp.
  by apply: eq_bigr=> z _; rewrite !mx2tfK.
Qed.

Lemma lift_multiply (K L : 'End('Ht t)) :
  lift_operator p K \o lift_operator p L = lift_operator p (K \o L).
Proof.
apply/tf2mxP=> x y; rewrite /lift_operator mx2tf_comp !mx2tfK /funf_comp product_entry.
transitivity (\sum_(z | z == write_basis p y (read_basis p z))
  (if x == write_basis p z (read_basis p x) then
    tf2mx K (read_basis p x) (read_basis p z) else 0) *
    tf2mx L (read_basis p z) (read_basis p y)).
- rewrite [RHS]big_mkcond; apply: eq_bigr=> z _.
  by case: (z == write_basis p y (read_basis p z))=> /=; rewrite ?mulr0.
- rewrite (reindex_onto (write_basis p y) (read_basis p)).
  + by move=> z /eqP->; rewrite read_write.
  + rewrite /comp.
    under eq_bigl do rewrite !read_write !eqxx.
    under eq_bigr do rewrite read_write overwrite.
    case: ifP=> _; first reflexivity.
    by rewrite big1 // => z _; rewrite mul0r.
Qed.

Lemma lift_linear : linear (lift_operator p).
Proof.
move=> a K L; apply/tf2mxP=> x y.
rewrite /lift_operator mx2tf_scale mx2tf_add !mx2tfK /funf_scale /funf_add.
case: (x == write_basis p y (read_basis p x))=> /=; last by rewrite mulr0 add0r.
by rewrite /tf2mx linearD linearZ /= !mxE.
Qed.

Lemma lift_sum (I : finType) (K : I -> 'End('Ht t)) :
  lift_operator p (\sum_i K i) = \sum_i lift_operator p (K i).
Proof.
by rewrite (linearlfE lift_linear) linear_sum.
Qed.

Lemma lift_isometry (U : 'FU('Ht t)) : lift_operator p U \is isolf.
Proof.
apply/isolfP.
by rewrite lift_adjoint lift_multiply isofE lift_identity.
Qed.

Lemma lift_complete (I : finType) (M : 'QM(I;'Ht t)) :
  \sum_i ((lift_operator p (M i))^A \o lift_operator p (M i)) = \1.
Proof.
under eq_bigr do rewrite lift_adjoint lift_multiply.
by rewrite -lift_sum (eqP (is_trpresv M)) lift_identity.
Qed.

End Lens.
End CoordinateChannels.

(* Every partial sum of a nonnegative family fits in a common budget. *)
Definition Fits (I : choiceType) (b : hermitian.C) (f : I -> hermitian.C) : Prop :=
  (forall i, 0 <= f i) /\ (forall J : {fset I}, psum f J <= b).
Arguments Fits {I} _ _.

Definition pull {I J : Type} (d : J -> option I) (f : I -> hermitian.C) j :=
  if d j is Some i then f i else 0.

Definition PartialInjection {I J : Type} (d : J -> option I) :=
  forall j k i, d j = Some i -> d k = Some i -> j = k.

(* Elementary finite sums, Tonelli for nonnegative families, and the
   bounded-partial-sum criterion. These propositions have no program inputs. *)
Record CountableMassLaws : Prop := {
  mass_zero : forall (I : choiceType) b, 0 <= b -> @Fits I b (fun _ => 0);
  mass_point : forall (I : choiceType) b (i : I) x,
    0 <= x -> x <= b -> Fits b (fun j => if j == i then x else 0);
  mass_shrink : forall (I : choiceType) b (f g : I -> hermitian.C),
    Fits b f -> (forall i, 0 <= g i <= f i) -> Fits b g;
  mass_pull : forall (I J : choiceType) b (d : J -> option I) f,
    PartialInjection d -> Fits b f -> Fits b (pull d f);
  mass_product : forall (I J : choiceType) b (u : I -> hermitian.C) (v : I -> J -> hermitian.C),
    Fits b u -> (forall i, Fits (u i) (v i)) ->
    Fits b (fun ij : (I * J)%type => v ij.1 ij.2);
  mass_scale : forall (I : choiceType) b (f : I -> hermitian.C) z,
    0 <= z -> Fits b f -> Fits (b * z) (fun i => f i * z);
  mass_enum : forall (I : finType) (f : I -> hermitian.C),
    (forall i, 0 <= f i) -> Fits (\sum_i f i)
      (fun j : nat => if List.nth_error (enum I) j is Some i then f i else 0);
  mass_total : forall (I : choiceType) b (f : I -> hermitian.C),
    Fits b f -> summable f /\ 0 <= sum f <= b
}.

(* A basis lens splits a tensor factor. Conjugation, reset, measurement,
   tensoring with |0><0|, and partial trace obey the usual finite matrix laws. *)
Record SubsystemLaws : Prop := {
  positive_zero_tensor : forall (A B : ihbFinType) (rho : 'End('Hs B)),
    rho \is psdlf -> @addzero A B rho \is psdlf;
  positive_discard : forall (A B : ihbFinType) (rho : 'End('Hs (A * B)%type)),
    rho \is psdlf -> @discard A B rho \is psdlf;
  unitary_factor : forall (w t : qType) (p : Coordinates w t) (U : Gate t) rho,
    coordinates_ok p -> rho \is psdlf ->
    let y := formso (lift_operator p U) rho in y \is psdlf /\ \Tr y = \Tr rho;
  reset_factor : forall (w t : qType) (p : Coordinates w t) (psi : Ket t) rho,
    coordinates_ok p -> rho \is psdlf ->
    let y := \sum_(i : eval_qtype t) formso (lift_operator p [> psi; t2tv i <]) rho in
    y \is psdlf /\ \Tr y = \Tr rho;
  instrument_factor : forall (w t o : qType) (p : Coordinates w t) (M : Instrument o t) rho,
    coordinates_ok p -> rho \is psdlf ->
    let y i := formso (lift_operator p (M i)) rho in
    (forall i, y i \is psdlf) /\ (\sum_i \Tr (y i)) = \Tr rho
}.

Definition positive (h : QStore) := let: existT _ rho := h in rho \is psdlf.

Definition mass (s : State) := weight (heap s).

Definition admissible (s : State) := positive (heap s).

Definition result_mass (o : option State) := if o is Some s then mass s else 0.

Definition preserves (s : State) (o : option State) := forall t, o = Some t ->
  admissible s -> admissible t /\ mass t = mass s.

Definition keeps_heap (h : QStore) (o : option State) := forall t, o = Some t -> heap t = h.

Lemma positive_weight s : admissible s -> 0 <= mass s.
Proof.
rewrite /admissible /mass; case: (heap s)=> [L rho]; exact: psdlf_trlf.
Qed.

Arguments positive_weight {s} _.

Lemma heap_preserves s o : keeps_heap (heap s) o -> preserves s o.
Proof.
by move=> H t /H E; rewrite /admissible /mass E.
Qed.

Lemma write_heap o p x s : keeps_heap (heap s) (write_value o p x s).
Proof.
elim: p x s=> [|n|A B l IH r JH] x s t /=.
- by move=> [->].
- rewrite /store_value; case: slot=> [z|]; case: o=> [m|] //=; by move=> [ <-].
- case: as_type=> [[a b]|] //=; case E: (write_value o l _ s)=> [mid|] //=.
  by move=> /JH ->; apply: (IH _ _ _ E).
Qed.

Lemma declare_heap d e o s : keeps_heap (heap s) (declare_value d e o s).
Proof.
rewrite /declare_value; case: slot=> [z|] //; case: e=> [e|] /=;
  [case: typed_value=> [v|] //|]; by move=> t [ <-].
Qed.

Lemma enter_heap p args views s : keeps_heap (heap s) (enter_proc p args views s).
Proof.
rewrite /enter_proc; case: andb=> //; case: bind_classical=> [l|] //=;
case: bind_qargs=> [env|] //=; by move=> t [ <-].
Qed.

Section Physics.
Variable math : SubsystemLaws.

Lemma alloc_mass r t s : preserves s (fresh_quantum (qdeclare r t) s).
Proof.
rewrite /preserves /fresh_quantum /=; case: (references s r)=> [v|] //.
rewrite /alloc /admissible /mass; case E: (heap s)=> [L rho] /=.
case: has=> //=; move=> u [ <-] /= pos; rewrite /weight /=.
split; first exact: (@positive_zero_tensor math (eval_qtype t)
  (eval_qtype (layout_type L)) rho pos).
by rewrite -(@trace_discard (eval_qtype t) (eval_qtype (layout_type L))
  (@allocate L (LocalRoot (fresh_id s)) t rho)) discard_addzero.
Qed.

Lemma close_mass parent L (rho : Density L) h :
  @close_prefix parent L rho = Some h -> rho \is psdlf -> positive h /\ weight h = \Tr rho.
Proof.
elim: L rho=> [|[r t] L IH] rho /=; case: layout_eqb=> //.
- by move=> [ <-].
- by move=> [ <-].
- move=> E P.
  have [pos tr] := IH _ E (@positive_discard math (eval_qtype t)
    (eval_qtype (layout_type L)) rho P).
  by split=> //; rewrite tr /release trace_discard.
Qed.

Lemma release_mass parent h out : release_to parent h = Some out -> positive h ->
  positive out /\ weight out = weight h.
Proof.
by case: h=> L rho; apply: close_mass.
Qed.

Lemma exit_mass before after : preserves after (scope_exit before after).
Proof.
rewrite /scope_exit; case E: release_to=> [h|] //=; move=> u [ <-] P.
exact: release_mass E P.
Qed.

Lemma return_mass before after : preserves after (return_to before after).
Proof.
rewrite /return_to; case E: release_to=> [h|] //=; move=> u [ <-] P.
exact: release_mass E P.
Qed.

(* Resolve the primitive only once, before branching on a measurement result. *)
Lemma gate_mass o r e s : preserves s (apply_view o r e s).
Proof.
rewrite /preserves /apply_view; case: single_view=> [v|] //=; case: view_type=> [t|] //=;
  case: typed_value=> [U|] //=.
rewrite /on_gate /with_coords /admissible /mass.
case E: (heap s)=> [L rho]; case: separatedb=> //.
move: (locate_ok v L); case: locate=> [[a p]|] //= ok.
case: eqP=> [eq|] //; subst t; move=> u [ <-] /= pos.
exact (@unitary_factor math (layout_type L) a p U rho ok pos).
Qed.

Lemma reset_mass o r e s : preserves s (init_view o r e s).
Proof.
rewrite /preserves /init_view; case: single_view=> [v|] //=; case: view_type=> [t|] //=;
  case: typed_value=> [psi|] //=.
rewrite /on_init /with_coords /admissible /mass.
case E: (heap s)=> [L rho]; case: separatedb=> //.
move: (locate_ok v L); case: locate=> [[a p]|] //= ok.
case: eqP=> [eq|] //; subst t; move=> u [ <-] /= pos.
exact (@reset_factor math (layout_type L) a p psi rho ok pos).
Qed.

End Physics.

Definition safe_family {I : choiceType} b (f : I -> option State) : Prop :=
  (forall i t, f i = Some t -> admissible t) /\ Fits b (fun i => result_mass (f i)).

Section ChoiceMass.
Variable sums : CountableMassLaws.

Lemma none_family (I : choiceType) b : 0 <= b -> @safe_family I b (fun _ => None).
Proof.
move=> b0; split=> //; exact: mass_zero sums _ _ b0.
Qed.

Lemma map_family (I : choiceType) b (f : I -> option State) k :
  safe_family b f -> (forall s, preserves s (k s)) ->
  safe_family b (fun i => bind (f i) k).
Proof.
move=> [pos B] K; split.
- move=> i t; case E: f=> [s|] //= h; exact: (K s t h (pos _ _ E)).1.
- apply: (mass_shrink sums _ B)=> i; case E: f=> [s|] /=; last by rewrite lexx.
  have P := pos _ _ E.
  case F: k=> [t|] /=.
  + have [p ->] := K s t F P.
    by rewrite positive_weight // lexx.
  + by rewrite lexx positive_weight.
Qed.

Lemma pull_family (I J : choiceType) b (d : J -> option I) f :
  PartialInjection d -> @safe_family I b f ->
  @safe_family J b (fun j => bind (d j) f).
Proof.
move=> D [P H]; split.
- by move=> j s; case: (d j)=> [i|] //=; apply: P.
- have E : (fun j => result_mass (bind (d j) f)) = pull d (fun i => result_mass (f i)).
    by apply: funext=> j; rewrite /pull; case: (d j).
  rewrite E.
  exact (@mass_pull sums I J b d (fun i => result_mass (f i)) D H).
Qed.

Lemma product_family (I J : choiceType) b (f : I -> option State)
  (g : State -> J -> option State) :
  safe_family b f -> (forall s, admissible s -> safe_family (mass s) (g s)) ->
  safe_family b (fun ij : (I * J)%type => bind (f ij.1) (fun s => g s ij.2)).
Proof.
move=> [P H] G; split.
- by move=> [i j] t /=; case E: f=> [s|] //=; apply: (G s (P _ _ E)).1.
- apply: (mass_product sums (fun i j => result_mass (bind (f i) (fun s => g s j))) H).
  move=> i; case E: f=> [s|] /=; first exact: (G s (P _ _ E)).2.
  exact: mass_zero sums _ _ (lexx _).
Qed.

Lemma write_family (I : choiceType) b (h : I -> QStore) f :
  (forall i, positive (h i)) -> Fits b (fun i => weight (h i)) ->
  (forall i, keeps_heap (h i) (f i)) -> safe_family b f.
Proof.
move=> P B K; split.
- by move=> i t /K E; rewrite /admissible E.
- apply: (mass_shrink sums _ B)=> i.
  case E: f=> [s|] /=.
  + by rewrite /mass (K _ _ E) (proj1 B) lexx.
  + by rewrite lexx (proj1 B).
Qed.

Lemma sample_family T o dst e s : admissible s ->
  safe_family (mass s) (fun i => sample_index T o dst e i s).
Proof.
move=> P; rewrite /sample_index; case: typed_value=> [d|] /=;
  last exact: (@none_family _ _ (positive_weight P)).
pose w i := sample_weight d i.
have w0 i : 0 <= w i := sample_weight_nonnegative d i.
have W : Fits 1 w by split=> // J; exact: (sample_weights_finite_bound d J).
apply: (write_family (fun i => scale_store (w i) (heap s))).
- move=> i; move: P; rewrite /admissible; case: (heap s)=> [L rho] /=.
  exact: psdlfZ (w0 i).
- have E : (fun i => weight (scale_store (w i) (heap s))) = fun i => w i * mass s.
    by apply: funext=> i; rewrite /mass; case: heap=> [L rho] /=; rewrite linearZ.
  have S := mass_scale sums (mass s) (positive_weight P) W.
  by rewrite E; rewrite mul1r in S.
- move=> i; case: (sample_outcome d i)=> [x|] /=; first exact: write_heap.
  by move=> t.
Qed.

Variable physics : SubsystemLaws.

Lemma measure_family o out dst e r s : admissible s ->
  safe_family (mass s) (fun i => measure_index o out dst e r i s).
Proof.
move=> P; have B0 := positive_weight P.
rewrite /measure_index; case: single_view=> [v|] //=; last exact: (@none_family _ _ B0).
case: view_type=> [t|] /=; last exact: (@none_family _ _ B0).
case: typed_value=> [M|] /=; last exact: (@none_family _ _ B0).
rewrite /on_measure /with_coords.
move: P B0; rewrite /admissible /mass.
case E: (heap s)=> [L rho] /= P B0.
have drop_all (N : nat -> option (eval_qtype out)) :
  safe_family (\Tr rho) (fun i => bind (N i) (fun _ => @None State)).
  have -> : (fun i => bind (N i) (fun _ => @None State)) = (fun _ => None)
    by apply: funext=> i; case: N.
  exact: (@none_family _ _ B0).
case: separatedb; last exact: drop_all.
move: (locate_ok v L); case: locate=> [[a p]|] /=; last by move=> _; apply: drop_all.
case: eqP=> [eq|neq] /=; last by move=> _; apply: drop_all.
subst t; move=> ok.
have [yp tr] := instrument_factor physics p M rho ok P.
pose y i := formso (lift_operator p (M i)) rho.
have nonneg i : 0 <= \Tr (y i) := psdlf_trlf (yp i).
have total := mass_enum sums _ _ nonneg.
rewrite tr in total.
split.
- move=> i final; case N: List.nth_error=> [x|] //=.
  by move=> /write_heap h; rewrite /admissible h /=; apply: yp.
- apply: (mass_shrink sums _ total)=> i.
  case: List.nth_error=> [x|] /=; last by rewrite lexx.
  case E': write_value=> [f|] /=.
  + by rewrite /mass (write_heap _ _ _ _ E') /= (nonneg x) lexx.
  + by rewrite lexx (nonneg x).
Qed.

End ChoiceMass.

(* Concrete finite-dimensional proofs of every physical mass obligation. *)
Module PhysicalInstance.
Lemma kraus_apply (I : finType) (H : chsType) (K : I -> 'End(H)) rho :
  (\sum_i formso (K i) rho) = krausso K rho.
Proof.
rewrite kraussoE; apply: eq_bigr=> i _.
by rewrite formsoE.
Qed.

Lemma gate_physical w t (p : Coordinates w t) (U : Gate t) rho :
  coordinates_ok p -> rho \is psdlf ->
  formso (lift_operator p U) rho \is psdlf /\
  \Tr (formso (lift_operator p U) rho) = \Tr rho.
Proof.
move=> valid pos; split; first exact: cp_psdP.
have /tpmapP H := formso_tp (IsoLf_Build (CoordinateChannels.lift_isometry p valid U)).
exact: H.
Qed.

Lemma reset_complete w t (p : Coordinates w t) (psi : Ket t) :
  coordinates_ok p -> trace_presv (fun i : eval_qtype t => lift_operator p [>psi; t2tv i<]).
Proof.
move=> valid; apply/eqP.
under eq_bigr do rewrite (CoordinateChannels.lift_adjoint p valid)
  (CoordinateChannels.lift_multiply p valid) adj_outp outp_comp ns_dot scale1r.
by rewrite -CoordinateChannels.lift_sum sumonb_out (CoordinateChannels.lift_identity p valid).
Qed.

Lemma reset_physical w t (p : Coordinates w t) (psi : Ket t) rho :
  coordinates_ok p -> rho \is psdlf ->
  (\sum_(i : eval_qtype t) formso (lift_operator p [>psi; t2tv i<]) rho) \is psdlf /\
  \Tr (\sum_(i : eval_qtype t) formso (lift_operator p [>psi; t2tv i<]) rho) = \Tr rho.
Proof.
move=> valid pos; rewrite kraus_apply; split; first exact: cp_psdP.
have /tpmapP H := krausso_tp (QMeasure_Build (reset_complete p psi valid)).
exact: H.
Qed.

Lemma instrument_physical w t o (p : Coordinates w t) (M : Instrument o t) rho :
  coordinates_ok p -> rho \is psdlf ->
  (forall i, formso (lift_operator p (M i)) rho \is psdlf) /\
  (\sum_i \Tr (formso (lift_operator p (M i)) rho)) = \Tr rho.
Proof.
move=> valid pos; split; first by move=> i; exact: cp_psdP.
rewrite -linear_sum /= kraus_apply.
have complete : trace_presv (fun i => lift_operator p (M i)).
  apply/eqP; exact: (@CoordinateChannels.lift_complete w t p valid (eval_qtype o) M).
have /tpmapP H := krausso_tp (QMeasure_Build complete).
exact: H.
Qed.

Definition subsystem_laws : SubsystemLaws :=
  {| positive_zero_tensor := QuantumChannels.prepare_positive;
    positive_discard := QuantumChannels.traceout_positive;
    unitary_factor := gate_physical;
    reset_factor := reset_physical;
    instrument_factor := instrument_physical |}.

End PhysicalInstance.

Fixpoint height (r : Route) : nat := match r with
  | Atomic | OutcomeIndex _ => 1 | Nested a => (height a).+1
  | ThenDo a b => (maxn (height a) (height b)).+1 end.

Definition limit_routes {T : Type} n (f : Route -> option T) r :=
  if (height r <= n)%N then f r else None.

Definition as_two r := if r is ThenDo a b then Some (a, b) else None.

Definition as_nested r := if r is Nested a then Some a else None.

Definition as_outcome r := if r is OutcomeIndex i then Some i else None.

Lemma inject_two : PartialInjection as_two.
Proof.
intros j k i Ej Ek; destruct j, k; cbn in *; try discriminate; congruence.
Qed.

Lemma inject_nested : PartialInjection as_nested.
Proof.
intros j k i Ej Ek; destruct j, k; cbn in *; try discriminate; congruence.
Qed.

Lemma inject_outcome : PartialInjection as_outcome.
Proof.
intros j k i Ej Ek; destruct j, k; cbn in *; try discriminate; congruence.
Qed.

Section Evaluation.
Variables (sums : CountableMassLaws) (physics : SubsystemLaws).

Lemma point_family s result : admissible s -> preserves s result ->
  safe_family (mass s) (fun r => if r == Atomic then result else None).
Proof.
move=> P H; move: H; case E: result=> [t|].
- move=> H; have [p eq] := H t erefl P; split.
  + by move=> r u; case: eqP=> // _ [ <-].
  + have e : (fun r => result_mass (if r == Atomic then Some t else None)) =
      (fun r => if r == Atomic then mass t else 0)
    by apply: funext=> r; case: eqP.
    rewrite e eq; exact: mass_point sums _ _ _ _ (positive_weight P) (lexx _).
- move=> _; have e : (fun r : Route => if r == Atomic then @None State else None) =
    (fun _ => None)
    by apply: funext=> r; case: eqP.
  by rewrite e; apply: none_family sums _ _ (positive_weight P).
Qed.

Lemma pure_has_mass s : preserves s (Some s).
Proof.
by move=> t [ <-].
Qed.

Lemma cutoff_atom n result : limit_routes n.+1 (fun r => if r == Atomic
  then result else @None State) =
  (fun r => if r == Atomic then result else None).
Proof.
apply: funext=> r; rewrite /limit_routes; case: eqP=> [->|ne] //; by case: leq.
Qed.

(* These rewrites simply read the constructors of a legal finite route. *)
Lemma cutoff_bind n (f : Route -> option State) (g : State -> Route -> option State) :
  limit_routes n.+1 (fun r => bind (as_two r) (fun ab => bind (f ab.1) (fun s => g s ab.2))) =
  (fun r => bind (as_two r) (fun ab => bind (limit_routes n f ab.1) (fun s =>
    limit_routes n (g s) ab.2))).
Proof.
apply: funext; case=> [|i|a|a b] /=; rewrite /limit_routes /=; try by case: leq.
rewrite ltnS geq_max.
case: (height a <= n)%N; case: (height b <= n)%N=> //=; by case: (f a).
Qed.

Lemma cutoff_nested n (f : Route -> option State) (k : State -> option State) :
  limit_routes n.+1 (fun r => bind (as_nested r) (fun a => bind (f a) k)) =
  (fun r => bind (as_nested r) (fun a => bind (limit_routes n f a) k)).
Proof.
apply: funext; case=> [|i|a|a b]; rewrite /limit_routes /= ?ltnS;
  by first [reflexivity | case: leq].
Qed.

Lemma cutoff_outcome n (f : nat -> option State) :
  limit_routes n.+1 (fun r => bind (as_outcome r) f) = (fun r => bind (as_outcome r) f).
Proof.
apply: funext; case=> [|i|a|a b]; rewrite /limit_routes /= ?ltnS;
  by first [reflexivity | case: leq].
Qed.

Lemma ext_cut n b f g : f =1 g -> safe_family b (limit_routes n g) ->
    safe_family b (limit_routes n f).
Proof.
by move=> /funext ->.
Qed.

Lemma truncate_safe n owner c s : admissible s ->
  safe_family (mass s) (limit_routes n (fun r => eval_route r owner c s)).
Proof.
elim: n c s owner=> [|n IH] c s owner P.
- have e : limit_routes 0 (fun r => eval_route r owner c s) = (fun _ => None)
    by apply: funext; case.
  by rewrite e; apply: none_family sums _ _ (positive_weight P).
- pose D (out : option State) := fun r : Route => if r == Atomic then out else None.
  have deterministic (out : option State) (h : preserves s out) :
    safe_family (mass s) (limit_routes n.+1 (D out))
    by rewrite /D cutoff_atom; apply: point_family P h.
  have zero : safe_family (mass s) (fun r : Route => @None State)
    by apply: none_family sums _ _ (positive_weight P).
  have dead : safe_family (mass s) (limit_routes n.+1 (fun r : Route => @None State)).
    have -> : limit_routes n.+1 (fun r : Route => @None State) = fun _ => None
      by apply: funext=> r; rewrite /limit_routes; case: leq.
    exact: zero.
  have child f k : @safe_family Route (mass s) (limit_routes n f) ->
    (forall x, preserves x (k x)) ->
    safe_family (mass s) (limit_routes n.+1 (fun r => bind (as_nested r)
      (fun a => bind (f a) k))).
    move=> A K; rewrite cutoff_nested.
    exact (@pull_family sums _ _ (mass s) as_nested (fun a => bind (limit_routes n f a) k)
      inject_nested (map_family sums k A K)).
  have binary f g : @safe_family Route (mass s) (limit_routes n f) ->
    (forall x, admissible x -> safe_family (mass x) (limit_routes n (g x))) ->
    safe_family (mass s) (limit_routes n.+1 (fun r => bind (as_two r) (fun ab =>
      bind (f ab.1) (fun x => g x ab.2)))).
    move=> A K; rewrite cutoff_bind.
    exact (@pull_family sums _ _ (mass s) as_two _ inject_two
      (product_family sums (fun x => limit_routes n (g x)) A K)).
  have atomic_index f : @safe_family (Choice.clone nat _) (mass s) f ->
    safe_family (mass s) (limit_routes n.+1 (fun r => bind (as_outcome r) f))
    by move=> F; rewrite cutoff_outcome;
      exact (@pull_family sums _ _ (mass s) as_outcome f inject_outcome F).
  case: c=> [| |a b|body|d initial|dst e|T dst e|e yes no|e body|dst p args rs|[x
    t]|r e|e r|out dst e r].
  + eapply (@ext_cut n.+1 (mass s) _ (D (Some s))); first by case.
    apply: deterministic; exact: pure_has_mass.
  + eapply (@ext_cut n.+1 (mass s) _ (fun _ => None)); first by case.
    exact: dead.
  + eapply (@ext_cut n.+1 (mass s) _ (fun r => bind (as_two r) (fun ab =>
      bind (eval_route ab.1 owner a s)
        (eval_route ab.2 owner b)))); first by case.
    exact (binary (fun r => eval_route r owner a s) (fun x r => eval_route r owner b x)
      (IH a s owner P) (fun x => IH b x owner)).
  + eapply (@ext_cut n.+1 (mass s) _ (fun r => bind (as_nested r) (fun a =>
      bind (eval_route a owner body s) (scope_exit s)))); first by case.
    exact (child (fun r => eval_route r owner body s) (scope_exit s)
      (IH body s owner P) (exit_mass physics s)).
  + eapply (@ext_cut n.+1 (mass s) _ (D (declare_value d initial owner s))); first by case.
    apply: deterministic; exact: heap_preserves _ (declare_heap _ _ _ _).
  + eapply (@ext_cut n.+1 (mass s) _ (D (bind (value_of owner s e) (fun x =>
      write_value owner dst x s)))); first by case.
    apply: deterministic.
    apply: heap_preserves.
    case: value_of=> [x|] //=; exact: write_heap.
  + eapply (@ext_cut n.+1 (mass s) _ (fun r => bind (as_outcome r) (fun i =>
      sample_index T owner dst e i s))); first by case.
    apply: atomic_index; exact: sample_family sums T owner dst e s P.
  + case E: (typed_value bool owner s e)=> [b|].
    * have R r : eval_route r owner (CIf e yes no) s =
        bind (as_nested r) (fun a => bind (eval_route a owner (if b then yes else no) s)
          (scope_exit s))
        by case: r=> //= a; rewrite E.
      rewrite (funext R); exact (child _ (scope_exit s) (IH (if b then yes else no) s owner P)
        (exit_mass physics s)).
    * have R r : eval_route r owner (CIf e yes no) s = None by case: r=> //= a; rewrite E.
      by rewrite (funext R).
  + case E: (typed_value bool owner s e)=> [[|]|].
    * pose first r := bind (eval_route r owner body s) (scope_exit s).
      have R r : eval_route r owner (CWhile e body) s = bind (as_two r)
        (fun ab => bind (first ab.1) (fun x => eval_route ab.2 owner (CWhile e body) x)).
        case: r=> //=; first by rewrite E.
        move=> a b; rewrite E /= /first; by case: eval_route.
      rewrite (funext R); apply (binary first (fun x r => eval_route r owner (CWhile e body)
        x)); last exact (fun x => IH (CWhile e body) x owner).
      have F : limit_routes n first = fun a => bind (limit_routes n (fun r =>
        eval_route r owner body s) a) (scope_exit s)
        by apply: funext=> a; rewrite /limit_routes /first; case: leq.
      rewrite F; exact (map_family sums (scope_exit s) (IH body s owner P)
        (exit_mass physics s)).
    * have R r : eval_route r owner (CWhile e body) s = D (Some s) r by case: r=> //=;
        rewrite E.
      rewrite (funext R); apply: deterministic; exact: pure_has_mass.
    * have R r : eval_route r owner (CWhile e body) s = None by case: r=> //=; rewrite E.
      by rewrite (funext R).
  + pose entry := bind (values_of owner s args) (fun vs =>
      bind (checked_registers (references s) rs) (fun views => enter_proc p vs views s)).
    pose finish done := bind (typed_value (proc_result p) (owner_name p) done (proc_return p))
      (fun a => bind (return_to s done) (write_value owner dst (Box a))).
    have R r : eval_route r owner (CCall dst p args rs) s = bind (as_nested r)
      (fun a => bind entry (fun begin => bind (eval_route a (owner_name p)
        (proc_body p) begin) finish)).
      case: r=> //= a; rewrite /entry /finish; case: values_of=> // v /=;
        by case: checked_registers.
    rewrite (funext R).
    case E: entry=> [begin|]; last first.
      apply: child (fun x => @None State) (fun x => Some x) _ _; last exact: pure_has_mass.
      have Z : limit_routes n (fun _ => @None State) = fun _ => None by apply: funext=> x;
        rewrite /limit_routes; case: leq.
      by rewrite Z.
    have h : heap begin = heap s.
      move: E; rewrite /entry; case: values_of=> [a|] //=; case: checked_registers=> [v|] //=.
      exact: enter_heap.
    have mh : mass begin = mass s := congr1 weight h.
    apply: child; first by rewrite -mh; apply: IH; rewrite /admissible h.
    move=> x; rewrite /finish; case: typed_value=> [v|] //=.
    case E': return_to=> [mid|] //=; move=> end_ /write_heap H PX.
    have [M eq] := return_mass physics _ _ E' PX.
    by rewrite /admissible /mass H.
  + eapply (@ext_cut n.+1 (mass s) _ (D (fresh_quantum (qdeclare x t) s))); first by case.
    apply: deterministic; exact (@alloc_mass physics x t s).
  + eapply (@ext_cut n.+1 (mass s) _ (D (init_view owner r e s))); first by case.
    apply: deterministic; exact (@reset_mass physics owner r e s).
  + eapply (@ext_cut n.+1 (mass s) _ (D (apply_view owner r e s))); first by case.
    apply: deterministic; exact (@gate_mass physics owner r e s).
  + eapply (@ext_cut n.+1 (mass s) _ (fun z => bind (as_outcome z) (fun i =>
      measure_index owner out dst e r i s))); first by case.
    apply: atomic_index; exact: measure_family sums physics owner out dst e r s P.
Qed.

End Evaluation.

Fixpoint max_height (rs : seq.seq Route) :=
  if rs is r :: rest then maxn (height r) (max_height rest) else 0%N.

Lemma member_height rs r : r \in rs -> (height r <= max_height rs)%N.
Proof.
elim: rs=> [|a rs IH] //=; rewrite seq.in_cons; move/orP=> [/eqP ->|/IH h];
  [exact: leq_maxl | exact: leq_trans h (leq_maxr _ _)].
Qed.

Section CompleteExecution.
Variables (sums : CountableMassLaws) (physics : SubsystemLaws).

Theorem all_routes_safe o c s : admissible s ->
  safe_family (mass s) (fun r => eval_route r o c s).
Proof.
move=> P.
pose run r := eval_route r o c s.
have H n := truncate_safe sums physics n o c s P.
have P' r t : run r = Some t -> admissible t.
  have K := (H (height r)).1 r t.
  by rewrite /limit_routes leqnn in K.
split=> //; split.
- move=> r; case E: (eval_route r o c s)=> [t|] /=; last exact: lexx.
  exact: positive_weight (P' r t E).
- move=> J.
  have B := (H (max_height (enum_fset J))).2.2 J.
  suff E : psum (fun r => result_mass (run r)) J =
    psum (fun r => result_mass (limit_routes (max_height (enum_fset J)) run r)) J
      by rewrite -E in B.
  rewrite /psum.
  apply: eq_bigr=> i _.
  by rewrite /limit_routes (@member_height (enum_fset J) (val i) (valP i)).
Qed.

Theorem command_event_mass o c s event : admissible s ->
  0 <= command_probability o c s event <= mass s.
Proof.
move=> P; have [H B] := all_routes_safe o c s P.
apply: (mass_total sums _).2.
apply: (mass_shrink sums _ B)=> r.
case E: eval_route=> [t|] /=; last by rewrite lexx.
have W := positive_weight (H _ _ E).
by case: event; rewrite ?lexx W.
Qed.

Theorem procedure_event_mass p args views s event : admissible s ->
  summable (fun r => if run_proc r p args views s is Some tx
    then if event tx.2 then mass tx.1 else 0 else 0) /\
  0 <= procedure_probability p args views s event <= mass s.
Proof.
move=> P.
rewrite /procedure_probability /route_sum /run_proc.
case E: enter_proc=> [begin|] /=;
  last exact: (mass_total sums (mass_zero sums _ _ (positive_weight P))).
have h := enter_heap _ _ _ _ E.
have PB : admissible begin by rewrite /admissible h.
have [O B] := all_routes_safe (owner_name p) (proc_body p) begin PB.
have mb : mass begin = mass s := congr1 weight h.
rewrite -mb.
apply: (mass_total sums).
apply: (mass_shrink sums _ B)=> r.
case R: eval_route=> [done|] /=; last by rewrite lexx.
have PD := O _ _ R.
have D := positive_weight PD.
case: typed_value=> [x|] /=; last by rewrite lexx D.
case E': return_to=> [t|] /=; last by rewrite lexx D.
have [PT M] := return_mass physics _ _ E' PD.
by case: event; rewrite ?M D lexx.
Qed.

End CompleteExecution.

Section Closed.
Variables (sums : CountableMassLaws) (physics : SubsystemLaws).

Definition normalized (h : QStore) := positive h /\ weight h = 1.

Lemma installed_normalized owner d h out : install_global owner d h = Some out ->
  normalized h -> normalized out.
Proof.
rewrite /install_global; case: view_type=> [t|].
- case: qType_eq_op=> // -[ <-]; exact: id.
- case: h=> L rho; rewrite /alloc; case: has=> // -[ <-] [P E]; split.
  + exact (@positive_zero_tensor physics _ _ rho P).
  + by rewrite /weight /= -(@trace_discard (eval_qtype (qdecl_type d))
      (eval_qtype (layout_type L))
      (@allocate L (GlobalRoot owner (qdecl_name d)) (qdecl_type d) rho)) discard_addzero.
Qed.

Lemma install_list_normalized {T : Type} (install : T -> QStore -> option QStore) items h out :
  (forall x a b, install x a = Some b -> normalized a -> normalized b) ->
  install_all install items h = Some out -> normalized h -> normalized out.
Proof.
move=> F; elim: items h => [|x xs IH] h /=; first by move=> [ <-].
case E: install=> [b|] //= H P; exact: IH b H (F _ _ _ E P).
Qed.

Lemma initial_normalized rt h out : install_initial rt h = Some out ->
  normalized h -> normalized out.
Proof.
case: rt=> [[owner x|i] t]; rewrite /install_initial /=; last by [].
case: h=> L rho; rewrite /alloc; case: has=> // -[ <-] [P E]; split.
- exact (@positive_zero_tensor physics _ _ rho P).
- by rewrite /weight /= -(@trace_discard (eval_qtype t) (eval_qtype (layout_type L))
    (@allocate L (GlobalRoot owner x) t rho)) discard_addzero.
Qed.

Lemma closed_start g L s : initial_state g L = Some s -> normalized (heap s).
Proof.
rewrite /initial_state; case E: install_all=> [h|] //= -[ <-] /=.
eapply (@install_list_normalized (Root * qreg.qType)%type install_initial L empty_store h);
  [|exact E|].
- exact: initial_normalized.
- split; [exact: outp_psd | by rewrite /weight /= outp_trlf onb_dot eqxx].
Qed.

Theorem closed_event_probability p g L event :
  0 <= closed_probability p g L event <= 1.
Proof.
rewrite /closed_probability; case E: initial_state=> [s|]; last by rewrite lexx ler01.
have [P N] := @closed_start g L s E.
have B := (procedure_event_mass sums physics p [::] [::] s event P).2.
by rewrite /mass N in B.
Qed.

End Closed.

Module CQMass.
Lemma fits_zero (I : choiceType) b : 0 <= b -> @Fits I b (fun _ => 0).
Proof.
move=> B; split=> [i|J]; [exact: lexx|by rewrite /psum big1].
Qed.

Lemma fits_point (I : choiceType) b (i : I) x :
  0 <= x -> x <= b -> Fits b (fun j => if j == i then x else 0).
Proof.
move=> X B; split; first by move=> j; case: ifP.
move=> J; change (psum (sunit_def i x) J <= b).
rewrite sunit_psum; case: ifP=> // _; exact: le_trans X B.
Qed.

Lemma fits_shrink (I : choiceType) b (f g : I -> hermitian.C) :
  Fits b f -> (forall i, 0 <= g i <= f i) -> Fits b g.
Proof.
move=> [F B] G; split; first by move=> i; exact: (andP (G i)).1.
move=> J; apply: (le_trans _ (B J)); rewrite /psum; apply: ler_sum=> i _.
exact: (andP (G (val i))).2.
Qed.

Lemma finite_list_sum (I : choiceType) (f : I -> hermitian.C) l :
  uniq l -> psum f [fset x in l]%fset = \sum_(x <- l) f x.
Proof.
move=> U; rewrite psum_seq_fsetE; apply: perm_big.
apply: uniq_perm=> // x; by rewrite inE.
Qed.

Lemma partial_pmap_unique (I J : choiceType) (d : J -> option I) :
  PartialInjection d -> forall l, uniq l -> uniq (pmap d l).
Proof.
move=> D; elim=> [|j l IH] //= /andP[N U].
case E: (d j)=> [i|] /=; last exact: IH U.
apply/andP; split; last exact: IH U.
apply/negP; rewrite mem_pmap; move/mapP=> [k K Eki].
have jk : j = k := D j k i E (esym Eki).
by move: N; rewrite jk K.
Qed.

Lemma fits_pull (I J : choiceType) b (d : J -> option I) f :
  PartialInjection d -> Fits b f -> Fits b (pull d f).
Proof.
move=> D [F B]; split; first by move=> j; rewrite /pull; case: (d j).
move=> S; have U : uniq (pmap d (enum_fset S)) :=
  @partial_pmap_unique I J d D (enum_fset S) (fset_uniq S).
have E := @finite_list_sum I f (pmap d (enum_fset S)) U.
rewrite big_pmap in E.
apply: (le_trans _ (B [fset x in pmap d (enum_fset S)]%fset)).
by rewrite E psum_seq_fsetE /pull /oapp.
Qed.

Lemma fits_product (I J : choiceType) b (u : I -> hermitian.C)
    (v : I -> J -> hermitian.C) :
  Fits b u -> (forall i, Fits (u i) (v i)) ->
  Fits b (fun ij : (I * J)%type => v ij.1 ij.2).
Proof.
move=> [U B] V; split; first by move=> [i j]; exact: (V i).1 j.
move=> S; apply: (le_trans (y := \sum_(i <- (fst @` S)%fset)
  \sum_(j <- (snd @` S)%fset) v i j)).
- rewrite pair_big_dep_cond /= big_seq_fsetE.
  apply: psum_ler; first by move=> [i j] _; exact: (V i).1 j.
  apply/fsubsetP=> [[i j] P]; rewrite !inE /= !andbT; apply/andP; split;
    apply/imfsetP; exists (i, j)=> //.
- rewrite big_seq_fsetE; under eq_bigr do rewrite big_seq_fsetE.
  apply: (le_trans _ (B (fst @` S)%fset)); rewrite /psum.
  apply: ler_sum=> i _; exact: (V (val i)).2.
Qed.

Lemma fits_scale (I : choiceType) b (f : I -> hermitian.C) z :
  0 <= z -> Fits b f -> Fits (b * z) (fun i => f i * z).
Proof.
move=> Z [F B]; split; first by move=> i; apply: mulr_ge0.
move=> S; rewrite /psum -mulr_suml; apply: ler_wpM2r=> //.
exact: B S.
Qed.

Lemma enumeration_unique (I : finType) n (x : I) :
  List.nth_error (enum I) n = Some x -> n = seq.index x (enum I).
Proof.
have U := enum_uniq I; move: U; elim: (enum I) n=> [|a l IH] [|n] //=.
- by move=> _ [ <-]; rewrite eqxx.
- move/andP=> [N U] E; have K := IH _ U E.
  have X : x \in l.
    move: E; clear K U IH N; elim: l n=> [|a' l IH] [|n] //=.
    + by move=> [ <-]; rewrite seq.in_cons eqxx.
    + by move=> /IH X; rewrite seq.in_cons X orbT.
  have ne : a != x by apply/eqP=> ax; move: N; rewrite ax X.
  by rewrite (negPf ne) K.
Qed.

Lemma fits_enum (I : finType) (f : I -> hermitian.C) :
  (forall i, 0 <= f i) -> Fits (\sum_i f i)
    (fun j : nat => if List.nth_error (enum I) j is Some i then f i else 0).
Proof.
move=> F; apply: fits_pull.
- move=> j k i J K; rewrite (@enumeration_unique I j i J) (@enumeration_unique I k i K);
    reflexivity.
- split=> // S; rewrite (big_fsetT f).
  apply: psum_ler=> //; exact: fsubsetT.
Qed.

Lemma fits_total (I : choiceType) b (f : I -> hermitian.C) :
  Fits b f -> summable f /\ 0 <= sum f <= b.
Proof.
move=> [F B].
have S : summable f.
  apply: psum_ubounded_summable; exists b=> J.
  by rewrite psum_abs_ge0E.
split=> //; apply/andP; split; rewrite /sum.
- apply: etlim_ge; first exact: norm_bounded_cvg S.
  move=> J; rewrite /psum; apply: sumr_ge0=> i _; exact: F.
- apply: etlim_le; first exact: norm_bounded_cvg S.
  exact: B.
Qed.

Definition countable_mass_laws : CountableMassLaws :=
  {| mass_zero := fits_zero; mass_point := fits_point; mass_shrink := fits_shrink;
    mass_pull := fits_pull; mass_product := fits_product; mass_scale := fits_scale;
    mass_enum := fits_enum; mass_total := fits_total |}.

End CQMass.

Theorem procedure_routes_safe p args views s : admissible s ->
  safe_family (mass s) (fun r => option_map fst (run_proc r p args views s)).
Proof.
move=> P; rewrite /run_proc; case E: enter_proc=> [begin|] /=.
- have h := enter_heap _ _ _ _ E.
  have PB : admissible begin by rewrite /admissible h.
  have B := all_routes_safe CQMass.countable_mass_laws PhysicalInstance.subsystem_laws
    (owner_name p) (proc_body p) begin PB.
  have mb : mass begin = mass s := congr1 weight h.
  pose finish done := bind (typed_value (proc_result p) (owner_name p) done (proc_return p))
    (fun _ => return_to s done).
  have Eq r : option_map fst
    (bind (eval_route r (owner_name p) (proc_body p) begin)
      (fun done => bind (typed_value (proc_result p) (owner_name p) done (proc_return p))
        (fun x => bind (return_to s done) (fun returned => Some (returned, Box x))))) =
    bind (eval_route r (owner_name p) (proc_body p) begin) finish.
    rewrite /finish; case: eval_route=> [done|] //=.
    case: typed_value=> [x|] //=; by case: return_to.
  rewrite (funext Eq) -mb.
  apply: (map_family CQMass.countable_mass_laws finish B).
  move=> done; rewrite /finish; case: typed_value=> [x|] //=.
  exact: (@return_mass PhysicalInstance.subsystem_laws s done).
- exact: none_family CQMass.countable_mass_laws _ _ (positive_weight P).
Qed.

Local Open Scope form_scope.

Lemma program_tensor (A B : ihbFinType) (K : 'End('Hs A)) (R : 'End('Hs B)) :
  @tensor2.tenf _ _ _ _ (product_space A B) (product_space A B) K R = tentf K R.
Proof.
apply/intro_tv=> u v.
rewrite tentf_apply.
exact: (@tenf_apply _ _ _ _ (product_space A B) (product_space A B) K R u v).
Qed.

Lemma local_branch (a b : qType) (K D : 'End('Ht a)) (S : 'End('Ht b)) :
  formso (lift_operator (left_coords a b) K) (tentf D S) =
  tentf (formso K D) S.
Proof.
by rewrite lift_left !formsoE tentf_adj !tentf_comp adjf1 comp_lfun1l comp_lfun1r.
Qed.

Section FirstMeasurement.
Variables (L : Layout) (rho : Density L).
Let L' := (LocalRoot 0, QBool) :: L.
Let v := VRegion (LocalRoot 0, [::]).
Let start := existT Density L' (@allocate L (LocalRoot 0) QBool rho).
Let M := (QMeasure.clone _ _ _ (@tmeas bool) _).

Definition first_measure (i : bool) := @on_measure QBool QBool v M i start.

Lemma first_allocation :
  has (fun entry => root_eqb (LocalRoot 0) entry.1) L = false ->
  alloc (LocalRoot 0) QBool (existT Density L rho) = Some start.
Proof.
by move=> fresh; rewrite /alloc fresh.
Qed.

(* The outcome index is the actual computational-basis measurement result. *)
Lemma first_measure_density (i : bool) :
  first_measure i =
  Some (existT Density L' (if i then 0 else @allocate L (LocalRoot 0) QBool rho)).
Proof.
rewrite /first_measure /on_measure /with_coords /v /start.
change (match @eqP qType QBool QBool return option QStore with
  | ReflectT e => Some (existT Density L' (formso (lift_operator
    (eq_rect QBool (Coordinates (layout_type L'))
      (left_coords QBool (layout_type L)) QBool e) (M i))
      (@allocate L (LocalRoot 0) QBool rho)))
  | ReflectF _ => None end = Some (existT Density L'
    (if i then 0 else @allocate L (LocalRoot 0) QBool rho))).
case: (@eqP qType QBool QBool)=> [e|//].
rewrite (eq_irrelevance e erefl).
rewrite /allocate /addzero !program_tensor local_branch.
rewrite /M /= /tmeas formsoE adj_outp outp_comp onb_dot.
case: i; rewrite /= ?scale0r ?scale1r ?comp_lfun0l ?ten0tf //.
by rewrite outp_comp onb_dot eqxx scale1r.
Qed.

Lemma first_measure_born (i : bool) :
  option_map weight (first_measure i) = Some (if i then 0 else \Tr rho).
Proof.
rewrite first_measure_density /=.
case: i=> /=.
- by rewrite linear0.
- by rewrite -(@trace_discard (eval_qtype QBool) (eval_qtype (layout_type L))
    (@allocate L (LocalRoot 0) QBool rho)) discard_addzero.
Qed.

End FirstMeasurement.

Local Close Scope form_scope.
Unset Implicit Arguments.
Local Open Scope string_scope.
Local Open Scope list_scope.

(* There is no alternative external context to substitute.  These results
   state the actual data on which default contexts and entry depend. *)
Theorem actual_owner_unique (p : Proc) (M N : ModuleObj) :
  proc_owner p = Some M -> proc_owner p = Some N -> M = N.
Proof.
congruence.
Qed.

Theorem actual_entry_context p M : proc_owner p = Some M ->
  entryC p = proc_parameters p ++ module_globals M /\
  entryQ p = proc_qparameters p ++ module_qglobals M.
Proof.
intro H; destruct (owner_context p M H) as [HC HQ].
unfold entryC, entryQ; now rewrite HC HQ.
Qed.

Theorem standalone_entry_context p : proc_owner p = None ->
  entryC p = proc_parameters p /\ entryQ p = proc_qparameters p.
Proof.
intro H; unfold entryC, entryQ, fieldsC, fieldsQ; rewrite H; now rewrite !app_nil_r.
Qed.

Definition EntryAgreement (p q : Proc) :=
  proc_parameters p = proc_parameters q /\
  proc_qparameters p = proc_qparameters q /\
  owner_name p = owner_name q /\ fieldsQ p = fieldsQ q.

Theorem enter_context p q args views (s : State) : EntryAgreement p q ->
  enter_proc p args views s = enter_proc q args views s.
Proof.
intros [HC [HQ [HN HF]]]; unfold enter_proc; now rewrite HC HQ HN HF.
Qed.

Theorem same_actual_owner_entry p q args views (s : State) :
  proc_owner p = proc_owner q ->
  proc_parameters p = proc_parameters q -> proc_qparameters p = proc_qparameters q ->
  enter_proc p args views s = enter_proc q args views s.
Proof.
intros HO HC HQ; apply enter_context; repeat split; try assumption;
  unfold owner_name, fieldsQ; now rewrite HO.
Qed.

Theorem recovered_context_is_default root path (p : Proc) :
  follow_path root path = Some (ProcNode p) ->
  recover_context root path = Some (entryC p, entryQ p).
Proof.
intro H; unfold recover_context; now rewrite H.
Qed.

Theorem recovery_path_independent root a b target :
  follow_path root a = Some target -> follow_path root b = Some target ->
  recover_context root a = recover_context root b.
Proof.
intros A B; unfold recover_context; now rewrite A B.
Qed.

Module ContextExecution.
Definition HasValueType (T : Type) (v : Value) := exists x : T, as_type T v = Some x.

(* A store is checked against actual modules recovered from the program root.
   This predicate supplies no declaration or code to execution. *)
Definition GlobalsConform (root : Node) (g : GlobalsStore) :=
  forall M, Reach root (ModuleNode M) -> forall d,
    In d (module_globals M) -> forall v,
    g (module_name M) (decl_name d) = Some v -> HasValueType (decl_type d) v.

Lemma declared_value_spec g owner d : declared_value_ok g owner d = true <->
  forall v, g owner (decl_name d) = Some v -> HasValueType (decl_type d) v.
Proof.
unfold declared_value_ok, HasValueType.
destruct (g owner (decl_name d)) as [value|].
- destruct (as_type (decl_type d) value) as [x|] eqn:E; split; intros H.
  + intros v [= <-].
    exists x.
    exact E.
  + reflexivity.
  + discriminate.
  + destruct (H value Logic.eq_refl) as [y K].
    rewrite E in K.
    discriminate.
- split; [intros _ v; discriminate|reflexivity].
Qed.

Definition globals_ok root g : bool :=
  match excluded_middle_informative (GlobalsConform root g) with
  | left _ => true | right _ => false end.

Theorem globals_ok_spec root g : globals_ok root g = true <-> GlobalsConform root g.
Proof.
unfold globals_ok.
destruct (excluded_middle_informative (GlobalsConform root g));
  split; intros; auto; discriminate || contradiction.
Qed.

Theorem initialized_values_conform root g L s :
  GlobalsConform root g -> initial_state g L = Some s -> GlobalsConform root (globals s).
Proof.
intros H; unfold initial_state.
destruct (install_all install_initial L empty_store); cbn [bind]; [|discriminate].
intros [= <-]; exact H.
Qed.

Theorem uninitialized_allowed root : globals_ok root (fun _ _ => None) = true.
Proof.
apply globals_ok_spec; intros M reached d declared v; discriminate.
Qed.

Lemma globals_conform_reachable root target g :
  GlobalsConform root g -> Reach root target -> GlobalsConform target g.
Proof.
intros H R M RM; apply H; eapply reach_trans; eassumption.
Qed.

Definition live_roots (s : State) (r : Root) := view_type (VRegion (r, [])) (heap s).

Definition globals_live (p : Proc) (s : State) :=
  forall q, CallReach p q -> forall M,
    proc_owner q = Some M -> forall d,
    In d (module_qglobals M) ->
    live_roots s (GlobalRoot (module_name M) (qdecl_name d)) = Some (qdecl_type d).

Record EntryAt (root : Node) (p : Proc) policy contract
    (args : list Value) (views : list View) (s : State) : Prop := {
  checked_live : CheckedInstance policy p contract (live_roots s) views (fresh_id s);
  checked_reach : Reach root (ProcNode p);
  checked_shared : SharedSchemaCoherent root;
  checked_values : GlobalsConform root (globals s);
  checked_global_roots : globals_live p s;
  checked_arguments : Forall2 (fun d v => HasValueType (decl_type d) v) (proc_parameters p) args
}.

Definition run_checked (r : Route) root p policy contract args views s
    (_ : EntryAt root p policy contract args views s) := run_proc r p args views s.

Theorem checked_local_ids_fresh root p policy contract args views s n T :
  EntryAt root p policy contract args views s ->
  live_roots s (LocalRoot n) = Some T -> lt n (fresh_id s).
Proof.
intro H; destruct (checked_live _ _ _ _ _ _ _ H) as [_ _ _ fresh _].
exact (fresh n T).
Qed.

Theorem same_owner_schema root m n :
  SharedSchemaCoherent root -> Reach root (ModuleNode m) -> Reach root (ModuleNode n) ->
  module_name m = module_name n ->
  module_globals m = module_globals n /\ module_qglobals m = module_qglobals n.
Proof.
intros H; apply H.
Qed.

(* Unqualified program expressions can observe the current owner's dictionary
   and the local frame. Other owner dictionaries do not contribute. *)
Lemma expression_owner_frame owner s t e :
  locals s = locals t ->
  (forall m, owner = Some m -> forall x, globals s m x = globals t m x) ->
  value_of owner s e = value_of owner t e.
Proof.
intros L G.
induction e as [x|A v|A B f e IH|a IHa b IHb]; cbn [value_of].
- unfold read_value.
  rewrite L.
  destruct (slot x (locals t)); [reflexivity|].
  destruct owner as [m|]; [apply G|]; reflexivity.
- reflexivity.
- now rewrite IH.
- now rewrite IHa IHb.
Qed.

Module Regression.
Definition owner : Name := "A".

CoFixpoint A : ModuleObj := ModuleDef owner [declare "x" unit; declare "y" unit] [] [copy]
with copy : Proc := ProcDef Classical (Some A) "copy" [] [] unit
  (CAssign (PVar "y") (EVar "x")) eunit.

Definition dirty : GlobalsStore := fun m x =>
  if String.eqb m owner && String.eqb x "x" then Some (Box true) else None.

Definition raw : State := MkState dirty [] empty_qenv empty_store 0.

Example copy_is_typed : ProcTyped copy.
Proof.
apply (proj2 (proc_typed_iff_body copy)); split.
- unfold ProcBodyTyped; cbn [fieldsC fieldsQ].
  split; [repeat constructor; simpl; intuition discriminate|].
  split; [reflexivity|].
  split; [|constructor].
  exists unit; split.
  + split; [apply T_Target; reflexivity|repeat constructor; simpl; tauto].
  + apply T_Var; reflexivity.
- intros q Hq; change (In q []) in Hq; contradiction.
Qed.

Example unchecked_copy_propagates_payload :
  exists out, eval_route Atomic (Some owner) (proc_body copy) raw = Some out /\
    globals out owner "y" = Some (Box true).
Proof.
eexists; split; reflexivity.
Qed.

Lemma bool_not_unit : @eq Type bool unit -> False.
Proof.
intro E.
assert (P : forall a b : bool, a = b).
{
  rewrite E; intros [] []; reflexivity.
}
specialize (P true false); discriminate.
Qed.

Example ill_typed_initial_value_is_rejected : globals_ok (ProcNode copy) dirty = false.
Proof.
destruct (globals_ok (ProcNode copy) dirty) eqn:B; [|reflexivity].
apply globals_ok_spec in B.
assert (R : Reach (ProcNode copy) (ModuleNode A)).
{
  apply reach_direct; apply direct_owner; reflexivity.
}
specialize (B A R (declare "x" unit) (or_introl Logic.eq_refl) (Box true) Logic.eq_refl).
destruct B as [x E].
change (as_type unit (Box true) = Some x) in E.
cbn [as_type] in E.
match type of E with context[excluded_middle_informative ?P] =>
  destruct (excluded_middle_informative P) as [wrong|] end.
- exfalso.
  exact (bool_not_unit wrong).
- discriminate.
Qed.

Example absent_initial_values_are_accepted :
  initial_state (fun _ _ => None) [] =
    Some (MkState (fun _ _ => None) [] empty_qenv empty_store 0).
Proof.
reflexivity.
Qed.

End Regression.
End ContextExecution.

Module ContextPreservation.
Import ContextExecution.

(* A local declaration still owns a slot when that slot has no value. *)
Definition payload (T : Type) (v : option Value) :=
  match v with Some w => HasValueType T w | None => True end.

Definition frame (ds : Context) (l : Locals) :=
  Forall2 (fun d kv => fst kv = decl_name d /\ payload (decl_type d) (snd kv)) ds l.

Definition valid root D (s : State) := GlobalsConform root (globals s) /\ frame D (locals s).

Lemma boxed (T : Type) (x : T) : HasValueType T (Box x).
Proof.
exists x; apply as_type_box.
Qed.

Lemma unboxed (T : Type) (v : Value) : HasValueType T v -> exists x : T, v = Box x.
Proof.
destruct v as [A u]; intros [x H].
cbn [as_type] in H.
destruct (excluded_middle_informative (A = T)) as [E|N]; last discriminate.
destruct E.
exists u; reflexivity.
Qed.

Lemma lookup_append x (D G : Context) : lookup x (D ++ G) =
  match lookup x D with Some t => Some t | None => lookup x G end.
Proof.
induction D as [|d ds IH]; simpl; auto.
destruct (String.eqb x (decl_name d)); auto.
Qed.

Lemma lookup_member x (G : Context) (T : Type) : lookup x G = Some T ->
  exists d, In d G /\ decl_name d = x /\ decl_type d = T.
Proof.
induction G as [|d ds IH]; simpl; first discriminate.
destruct (String.eqb_spec x (decl_name d)) as [E|N].
- intros [= <-]; exists d; auto.
- intros H; destruct (IH H) as [d0 [? [? ?]]]; exists d0; auto.
Qed.

Lemma member_lookup (G : Context) d : NoDup (names G) -> In d G ->
  lookup (decl_name d) G = Some (decl_type d).
Proof.
induction G as [|a ds IH]; simpl; [tauto|].
intros H [E|I].
- subst; now rewrite String.eqb_refl.
- inversion H as [|? ? N ND]; subst.
  destruct (String.eqb_spec (decl_name d) (decl_name a)); [|exact (IH ND I)].
  exfalso; apply N.
  rewrite <- e.
  now apply in_map.
Qed.

Lemma global_distinct (D G : Context) Q :
  NoDup (names (D ++ G) ++ qnames Q) -> NoDup (names G).
Proof.
unfold names; rewrite map_app.
intro H.
exact (NoDup_app_remove_l _ _ (NoDup_app_remove_r _ _ H)).
Qed.

Lemma read_frame (D : Context) l x : frame D l ->
  match lookup x D, slot x l with
  | Some T, Some w => payload T w | None, None => True | _, _ => False end.
Proof.
induction 1 as [|d [k v] ds ls [K P] F IH]; simpl; auto.
simpl in K, P.
subst k.
destruct (String.eqb x (decl_name d)); auto.
Qed.

Definition OwnerReach (root : Node) (o : Origin) :=
  match o with None => True | Some M => Reach root (ModuleNode M) end.

Lemma proc_owner_reachable root p : Reach root (ProcNode p) -> OwnerReach root (proc_owner p).
Proof.
intro H; unfold OwnerReach; destruct (proc_owner p) as [M|] eqn:E; [|exact I].
eapply reach_trans; [exact H|apply reach_direct; now apply direct_owner].
Qed.

Lemma read_typed root o D s x T v : OwnerReach root o -> valid root D s ->
  lookup x (D ++ origin_fieldsC o) = Some T -> read_value (origin_name o) s x =
    Some v -> HasValueType T v.
Proof.
intros R [W F].
rewrite lookup_append.
unfold read_value.
have K := read_frame D (locals s) x F.
destruct (lookup x D) as [t|]; destruct (slot x (locals s)) as [[w|]|]; try contradiction;
  try discriminate.
- intros [= <-] [= <-]; exact K.
- intros H E.
  destruct (lookup_member _ _ _ H) as [d [D0 [X Y]]].
  destruct o as [M|].
  + subst x T.
    exact (W M R d D0 v E).
  + change (In d []) in D0.
    contradiction.
Qed.

Lemma expression root o D s e T : OwnerReach root o -> valid root D s ->
  ExprTyped (D ++ origin_fieldsC o) e T ->
  forall v, value_of (origin_name o) s e = Some v -> HasValueType T v.
Proof.
intros R S Ty; induction Ty as [x T L|T u|A B f e Ty IH|A B a b Ta IHa Tb IHb];
  simpl; intros v E.
- exact (read_typed _ _ _ _ _ _ _ R S L E).
- injection E as <-.
  apply boxed.
- destruct (value_of (origin_name o) s e); cbn [bind] in E; try discriminate.
  destruct (as_type A v0); inversion E; apply boxed.
- destruct (value_of (origin_name o) s a) as [x|] eqn:X; cbn [bind] in E; try discriminate.
  destruct (value_of (origin_name o) s b) as [y|] eqn:Y; cbn [bind] in E; try discriminate.
  destruct (unboxed _ _ (IHa x Logic.eq_refl)) as [u ->].
  destruct (unboxed _ _ (IHb y Logic.eq_refl)) as [w ->].
  inversion E; apply boxed.
Qed.

Lemma local_write (D : Context) l x (v : Value) T : frame D l -> lookup x D = Some T ->
  HasValueType T v -> frame D (update_local x v l).
Proof.
induction 1 as [|d [k u] ds ls [K P] F IH]; simpl; first discriminate.
cbn in K, P.
subst k.
destruct (String.eqb x (decl_name d)).
- intros [= <-] Vt.
  constructor; [split; trivial|exact F].
- intros E Vt.
  constructor; [split; trivial|exact (IH E Vt)].
Qed.

Lemma store_preserves root o D s x T v t : SharedSchemaCoherent root -> OwnerReach root o ->
  NoDup (names (origin_fieldsC o)) -> valid root D s ->
  lookup x (D ++ origin_fieldsC o) = Some T -> HasValueType T v -> store_value (origin_name o)
    s x v = Some t -> valid root D t.
Proof.
intros Share R WF [W F] L Vt.
rewrite lookup_append in L.
unfold store_value.
have K := read_frame D (locals s) x F.
destruct (lookup x D) as [A|] eqn:A0; destruct (slot x (locals s)) as [p|]; try contradiction.
- intros [= <-]; split; first exact W.
  injection L as <-.
  exact (local_write _ _ _ _ _ F A0 Vt).
- destruct o as [N|]; [|discriminate].
  intros [= <-]; split; last exact F.
  intros M RM d J w.
  cbn.
  destruct (String.eqb_spec (module_name M) (module_name N)) as [NM|NM]; cbn.
  + destruct (String.eqb_spec (decl_name d) x) as [E|E]; cbn.
    * intros [= <-].
      subst x.
      have Schema := proj1 (Share N M R RM (Logic.eq_sym NM)).
      have JN : In d (module_globals N) by now rewrite Schema.
      have Z := member_lookup _ _ WF JN.
      rewrite L in Z.
      injection Z as <-.
      exact Vt.
    * exact (W M RM d J w).
  + exact (W M RM d J w).
Qed.

Lemma target root o D p T : SharedSchemaCoherent root -> OwnerReach root o ->
  PatternTyped (D ++ origin_fieldsC o) p T -> NoDup (names (origin_fieldsC o)) ->
  forall s v t, valid root D s -> HasValueType T v -> write_value (origin_name o) p v s =
    Some t -> valid root D t.
Proof.
intros Share R Ty; induction Ty as [T|x T L|A B p q P IHp Q IHq]; intros WF s v t S Vt E;
  cbn [write_value] in E.
- injection E as <-; exact S.
- eapply store_preserves; eassumption.
- destruct (as_type (A*B)%type v) as [[a b]|] eqn:Z; cbn [bind fst snd] in E; try discriminate.
  destruct (write_value (origin_name o) p (Box a) s) as [u|] eqn:M;
    cbn [bind] in E; try discriminate.
  eapply IHq; [exact WF|eapply IHp; [exact WF|exact S|apply boxed|exact M]|apply boxed|exact E].
Qed.

Lemma after_app c (D G : Context) : context_after (D ++ G) c = context_after D c ++ G.
Proof.
revert D; induction c; intros; cbn; auto.
now rewrite IHc1 IHc2.
Qed.

Lemma frame_names D l : frame D l -> map fst l = names D.
Proof.
induction 1 as [| d [k v] D l [K P] F IH]; simpl; auto.
cbn in K.
now rewrite K IH.
Qed.

Lemma slot_absent x (l : Locals) : ~ In x (map fst l) -> slot x l = None.
Proof.
induction l as [|[k v] l IH]; simpl; auto.
intros N.
destruct (String.eqb_spec x k); [exfalso; apply N; auto|].
apply IH; tauto.
Qed.

Lemma slot_present x (l : Locals) : In x (map fst l) -> exists v, slot x l = Some v.
Proof.
induction l as [|[k v] l IH]; simpl; [tauto|].
destruct (String.eqb_spec x k); [eauto|].
intros [E|I]; [congruence|auto].
Qed.

Definition old_slot l (kv : Name * option Value) :=
  match slot (fst kv) l with Some _=> true | None=> false end.

Lemma filter_existing (l old : Locals) : (forall x, In x (map fst l) -> In x (map fst old)) ->
  filter (old_slot old) l = l.
Proof.
induction l as [|[x v] l IH]; simpl; auto.
intros H.
destruct (slot_present x old (H x (or_introl Logic.eq_refl))) as [w Z].
unfold old_slot at 1.
cbn [fst].
rewrite Z.
f_equal; apply IH; intros; apply H; tauto.
Qed.

Lemma exit_frame D old extra l : frame D old -> frame (extra ++ D) l ->
  NoDup (names (extra ++ D)) -> frame D (filter (old_slot old) l).
Proof.
intros F.
have Names := frame_names _ _ F.
revert l; induction extra as [|d ds IH]; cbn.
- intros l L U0.
  rewrite filter_existing; auto.
  intros x; rewrite Names (frame_names _ _ L); auto.
- intros l L Uniq.
  inversion L as [|d0 [k v] ds0 tl [K P] FT]; subst; clear L.
  inversion Uniq as [|? ? N Nd]; subst.
  cbn in K; subst k.
  have A : slot (decl_name d) old = None.
  {
    apply slot_absent.
    rewrite Names.
    intros V0.
    apply N.
    unfold names; rewrite map_app; apply in_or_app; auto.
  }
  cbn [filter].
  unfold old_slot at 1.
  cbn [fst].
  rewrite A.
  apply IH; assumption.
Qed.

Lemma scoped root D (s t u : State) c : frame D (locals s) ->
  valid root (context_after D c) t ->
  NoDup (names (context_after D c)) -> scope_exit s t = Some u -> valid root D u.
Proof.
intros F [W L] ND; unfold scope_exit.
destruct (release_to _ _) as [h|]; cbn [bind]; [|discriminate].
intros [= <-]; split; first exact W.
have E : context_after D c = context_after [] c ++ D := after_app c [] D.
rewrite E in L ND.
exact (exit_frame D _ (context_after [] c) _ F L ND).
Qed.

Lemma bound_frame ds vs l : bind_classical ds vs = Some l -> frame ds l.
Proof.
revert vs l; induction ds as [|d ds IH]; intros [|v vs] l; cbn [bind_classical];
  try discriminate.
- intros [= <-]; constructor.
- destruct (as_type (decl_type d) v) as [w|]; cbn [bind]; try discriminate.
  destruct (bind_classical ds vs) as [tl|] eqn:T; cbn [bind]; try discriminate.
  intros [= <-]; constructor; [split; [reflexivity|apply boxed]|exact (IH _ _ T)].
Qed.

Lemma entered root p vs views (s t : State) : GlobalsConform root (globals s) ->
  enter_proc p vs views s = Some t -> valid root (proc_parameters p) t.
Proof.
intros W; unfold enter_proc.
destruct (andb _ _); [|discriminate].
destruct (bind_classical (proc_parameters p) vs) as [l|] eqn:L; cbn [bind]; [|discriminate].
destruct (bind_qargs _ _) as [env|]; cbn [bind]; [|discriminate].
intros [= <-]; split; auto.
exact (bound_frame _ _ _ L).
Qed.

Lemma returned root D (s t u : State) : frame D (locals s) -> GlobalsConform root (globals t) ->
  return_to s t = Some u -> valid root D u.
Proof.
intros F W.
unfold return_to.
destruct (release_to _ _); cbn [bind]; [|discriminate].
intros [= <-]; split; assumption.
Qed.

Lemma declared root o D d e (s t : State) : valid root D s -> declare_value d e (origin_name o)
  s = Some t -> valid root (d :: D) t.
Proof.
intros [W F].
unfold declare_value.
destruct (slot _ _); first discriminate.
destruct e as [e|]; [destruct (typed_value (decl_type d) (origin_name o) s e);
  cbn [bind]; try discriminate|];
intros [= <-]; split; try exact W; constructor; try exact F; split;
  [reflexivity|apply boxed|reflexivity|exact I].
Qed.

Lemma local_distinct (D G : Context) Q : NoDup (names (D ++ G) ++ qnames Q) -> NoDup (names D).
Proof.
unfold names; rewrite map_app.
intros H.
apply (NoDup_app_remove_r _ _ (NoDup_app_remove_r _ _ H)).
Qed.

Lemma distinct_after k o D Q c : LocalCmdTyped k o (D ++ origin_fieldsC o) Q c ->
  NoDup (names (D ++ origin_fieldsC o) ++ qnames Q) ->
  NoDup (names (context_after D c ++ origin_fieldsC o) ++ qnames (qcontext_after Q c)).
Proof.
rewrite <- after_app.
apply checked_local_context_remains_distinct.
Qed.

Ltac open_binds E :=
  repeat match type of E with bind ?x ?f = Some _ =>
    let H := fresh "step" in destruct x eqn:H; cbn [bind] in E; try discriminate end.

Lemma draws root k o D Q A dst e i s t : SharedSchemaCoherent root -> OwnerReach root o ->
  LocalCmdTyped k o (D ++ origin_fieldsC o) Q (CSample A dst e) ->
  NoDup (names (origin_fieldsC o)) -> valid root D s -> sample_index A (origin_name o)
    dst e i s = Some t -> valid root D t.
Proof.
intros Share R [[PT _] _] WF S E.
unfold sample_index in E; open_binds E.
eapply target; [exact Share|exact R|exact PT|exact WF| | |exact E]; [exact S|apply boxed].
Qed.

Lemma observed root k o D Q out dst e r i s t : SharedSchemaCoherent root ->
  OwnerReach root o ->
  LocalCmdTyped k o (D ++ origin_fieldsC o) Q (CMeasure out dst e r) ->
  NoDup (names (origin_fieldsC o)) -> valid root D s -> measure_index (origin_name o) out dst e
    r i s = Some t -> valid root D t.
Proof.
intros Share R [_ Htypes] WF S E.
destruct (reg_type Q r) as [ty|] eqn:Hreg; [|contradiction].
destruct Htypes as [_ [PT _]].
unfold measure_index in E; open_binds E.
eapply target; [exact Share|exact R|exact PT|exact WF| | |exact E]; [exact S|apply boxed].
Qed.

Lemma assigned root k o D Q dst e s t : SharedSchemaCoherent root -> OwnerReach root o ->
  LocalCmdTyped k o (D ++ origin_fieldsC o) Q (CAssign dst e) ->
  NoDup (names (origin_fieldsC o)) -> valid root D s ->
  (take v <- value_of (origin_name o) s e in write_value (origin_name o) dst v s) =
    Some t -> valid root D t.
Proof.
intros Share R [A [[PT _] ET]] WF S E.
open_binds E.
eapply target; [exact Share|exact R|exact PT|exact WF|exact S|eapply expression;
  eassumption|exact E].
Qed.

Definition CheckedCalls root c := forall p, In p (calls c) ->
  Reach root (ProcNode p) /\ ProcTyped p.

Lemma checked_calls_app root a b : CheckedCalls root (CSeq a b) ->
  CheckedCalls root a /\ CheckedCalls root b.
Proof.
unfold CheckedCalls; cbn [calls]; intro H; split;
  intros q Hq; apply H; apply in_or_app; tauto.
Qed.

Lemma checked_calls_body root p : Reach root (ProcNode p) -> ProcTyped p ->
  CheckedCalls root (proc_body p).
Proof.
intros Rp P q Hq; split.
- eapply reach_trans; [exact Rp|apply reach_direct; now apply direct_call].
- exact (procedure_callees_checked p q P Hq).
Qed.

(* Finite route induction remains valid for cyclic and recursive procedures. *)
Theorem command_preserves r root : SharedSchemaCoherent root -> forall k o D Q c s t,
  OwnerReach root o -> CheckedCalls root c -> LocalCmdTyped k o (D ++ origin_fieldsC o) Q c ->
  NoDup (names (D ++ origin_fieldsC o) ++ qnames Q) -> valid root D s ->
  eval_route r (origin_name o) c s = Some t -> valid root (context_after D c) t.
Proof.
intro Share.
induction r as [|i|r IH|a IHa b IHb]; intros k o D Q c s t R CC Ty Un S E;
  have WF := global_distinct _ _ _ Un;
  destruct c as [| |c1 c2|body|d init|dst e|A dst e|e yes no|e body|dst p es
    rs|d|rr e|e rr|out dst e rr];
  cbn [eval_route] in E; try discriminate.
all: cbn [ context_after ].
- injection E as <-; exact S.
- eapply declared; eassumption.
- eapply assigned; eassumption.
- open_binds E.
  destruct b; [discriminate|injection E as <-; exact S].
- unfold fresh_quantum in E.
  destruct (references s (qdecl_name d)); first discriminate.
  open_binds E; injection E as <-; exact S.
- unfold init_view in E; open_binds E; injection E as <-; exact S.
- unfold apply_view in E; open_binds E; injection E as <-; exact S.
- eapply draws; eassumption.
- eapply observed; eassumption.
- open_binds E.
  have after := IH k o D Q body s _ R CC Ty Un S step.
  have ND := local_distinct _ _ _ (distinct_after k o D Q body Ty Un).
  exact (scoped root D s _ t body (proj2 S) after ND E).
- open_binds E.
  destruct Ty as [condition [Y N]].
  destruct (checked_calls_app root yes no CC) as [CY CN].
  destruct b.
  + have after := IH k o D Q yes s _ R CY Y Un S step0.
    have ND := local_distinct _ _ _ (distinct_after k o D Q yes Y Un).
    exact (scoped root D s _ t yes (proj2 S) after ND E).
  + have after := IH k o D Q no s _ R CN N Un S step0.
    have ND := local_distinct _ _ _ (distinct_after k o D Q no N Un).
    exact (scoped root D s _ t no (proj2 S) after ND E).
- destruct (CC p (or_introl Logic.eq_refl)) as [Rp Pty].
  destruct Ty as [_ [[PT _] _]].
  open_binds E.
  apply procedure_uses_own_context in Pty as [names_ok [_ [[body_ok _] ret_ok]]].
  have start := entered _ _ _ _ _ _ (proj1 S) step1.
  have PR := proc_owner_reachable root p Rp.
  have BC := checked_calls_body root p Rp (proj2 (CC p (or_introl Logic.eq_refl))).
  have done := IH _ _ _ _ _ _ _ PR BC body_ok names_ok start step2.
  have back := returned _ _ _ _ _ (proj2 S) (proj1 done) step4.
  eapply target; [exact Share|exact R|exact PT|exact WF|exact back|apply boxed|exact E].
- destruct Ty as [T1 T2].
  destruct (checked_calls_app root c1 c2 CC) as [C1 C2].
  rewrite after_app in T2.
  open_binds E.
  eapply IHb; [exact R|exact C2|exact T2|eapply distinct_after; eassumption|eapply IHa;
    eassumption|exact E].
- destruct Ty as [test body_ok].
  open_binds E.
  destruct b0; [|discriminate].
  open_binds E.
  have mid := IHa k o D Q body s _ R CC body_ok Un S step0.
  have ND := local_distinct _ _ _ (distinct_after _ _ _ _ _ body_ok Un).
  have back := scoped _ _ _ _ _ body (proj2 S) mid ND step1.
  exact (IHb k o D Q (CWhile e body) _ t R CC (conj test body_ok) Un back E).
Qed.

Theorem procedure_preserves r root p args views (s t : State) v :
  SharedSchemaCoherent root -> Reach root (ProcNode p) -> ProcTyped p ->
    GlobalsConform root (globals s) ->
  run_proc r p args views s = Some (t, v) ->
  GlobalsConform root (globals t) /\ locals t = locals s /\ HasValueType (proc_result p) v.
Proof.
intros Share Rp P S E.
unfold run_proc in E.
open_binds E.
pose proof P as P0.
apply procedure_uses_own_context in P as [N [_ [[B _] ret]]].
have start := entered _ _ _ _ _ _ S step.
have PR := proc_owner_reachable root p Rp.
have CC := checked_calls_body root p Rp P0.
have done := command_preserves r root Share _ _ _ _ _ _ _ PR CC B N start step0.
unfold return_to in step2.
open_binds step2; injection step2 as <-.
injection E as <- <-.
split; first exact (proj1 done).
split; [reflexivity|apply boxed].
Qed.

Corollary checked_execution r root p policy contract args views s t v
  (cert : EntryAt root p policy contract args views s) :
  run_checked r root p policy contract args views s cert = Some (t, v) ->
  GlobalsConform root (globals t) /\ locals t = locals s /\ HasValueType (proc_result p) v.
Proof.
apply procedure_preserves.
- exact (checked_shared _ _ _ _ _ _ _ cert).
- exact (checked_reach _ _ _ _ _ _ _ cert).
- destruct (checked_live _ _ _ _ _ _ _ cert) as [[T _ _] _ _ _ _].
  exact (proc_wf_typed p T).
- exact (checked_values _ _ _ _ _ _ _ cert).
Qed.

Lemma layout_equal L K : layout_eqb L K = true -> L = K.
Proof.
revert K; induction L as [|[r t] L IH]; intros [|[s u] K]; cbn [layout_eqb];
  try discriminate; auto.
rewrite !andb_true_iff root_eqb_spec.
intros [[E1 E2] E].
have U0 : t = u := ssrbool.elimT eqtype.eqP E2.
subst r u.
now rewrite (IH _ E).
Qed.

Lemma closed_layout L target (rho : Density L) h :
  @close_prefix target L rho = Some h -> projT1 h = target.
Proof.
revert rho; induction L as [|[r t] L IH]; intro rho; cbn [close_prefix].
- destruct (layout_eqb target []) eqn:E; [|discriminate].
  intros [= <-]; symmetry; exact (layout_equal _ _ E).
- destruct (layout_eqb target ((r, t) :: L)) eqn:E; [|apply IH].
  intros [= <-]; symmetry; exact (layout_equal _ _ E).
Qed.

Theorem procedure_restores_views r p args views (s t : State) v :
  run_proc r p args views s = Some (t, v) ->
  references t = references s /\ projT1 (heap t) = projT1 (heap s) /\
  forall view, view_type view (heap t) = view_type view (heap s).
Proof.
intros E; unfold run_proc in E; open_binds E.
unfold return_to in step2; open_binds step2.
injection step2 as <-.
injection E as <- <-.
split; [reflexivity|].
change (projT1 q = projT1 (heap s) /\ forall view, view_type view q = view_type view (heap s)).
destruct (heap s1) as [L rho] eqn:A0.
have K := closed_layout L _ rho _ step3.
split; first exact K.
intros view; unfold view_type; now rewrite K.
Qed.

Corollary global_roots_stay_live r p args views s t v :
  globals_live p s -> run_proc r p args views s = Some (t, v) -> globals_live p t.
Proof.
intros Live E q reached m owner d J.
destruct (procedure_restores_views r p args views s t v E) as [_ [_ V0]].
unfold live_roots.
rewrite V0.
exact (Live q reached m owner d J).
Qed.

End ContextPreservation.

(* Finite prefixes and call permissions (Definitions 12 and 25, Theorem 10).
   Only the branch semantics counts probabilities. This small-step relation
   observes intermediate control, including prefixes with no normal return. *)
Module Prefixes.
(* A suspended frame contains no quantum state. The live joint state and the
   fresh counter are taken from the returning execution. *)
Record Saved := Save {
  old_locals : Locals;
  old_references : QEnv;
  old_layout : Layout
}.

Definition save s := Save (locals s) (references s) (projT1 (heap s)).

Definition close (f : Saved) (s : State) :=
  take h <- release_to (old_layout f) (heap s) in
  Some (MkState (globals s)
    (List.filter (fun kv => match slot (fst kv) (old_locals f) with
      | Some _ => true | None => false end) (locals s))
    (old_references f) h (fresh_id s)).

Definition restore (f : Saved) (s : State) :=
  take h <- release_to (old_layout f) (heap s) in
  Some (MkState (globals s) (old_locals f) (old_references f) h (fresh_id s)).

Lemma close_saved s t : close (save s) t = scope_exit s t.
Proof.
reflexivity.
Qed.

Lemma restore_saved s t : restore (save s) t = return_to s t.
Proof.
reflexivity.
Qed.

Inductive Task :=
| Begin (args : list Value) (views : list View)
| Run (body : Cmd)
| Close (before : Saved)
| Resume (caller : Proc) (dst : Pattern) (before : Saved)
| Yield (before : Saved).

Inductive Config :=
| At (current : Proc) (stack : list Task) (memory : State)
| Returned (memory : State) (result : Value).

Definition initial p args views s := At p [Begin args views] s.

Definition primitive (c : Cmd) : bool :=
  match c with
  | CSeq _ _ | CBlock _ | CIf _ _ _ | CWhile _ _ | CCall _ _ _ _ => false
  | _ => true
  end.

(* Abort and undefined operations have no successor. The primitive rule
   reuses the actual branch interpreter, including sampling and measurement. *)
Inductive Step : Config -> Config -> Prop :=
| Enter p args views s start :
  enter_proc p args views s = Some start ->
  Step (initial p args views s) (At p [Run (proc_body p); Yield (save s)] start)
| Basic p c k s t r :
  primitive c = true -> eval_route r (owner_name p) c s = Some t ->
  Step (At p (Run c :: k) s) (At p k t)
| Sequence p a b k s :
  Step (At p (Run (CSeq a b) :: k) s) (At p (Run a :: Run b :: k) s)
| Block p c k s :
  Step (At p (Run (CBlock c) :: k) s) (At p (Run c :: Close (save s) :: k) s)
| Test p e a b k s test :
  typed_value bool (owner_name p) s e = Some test ->
  Step (At p (Run (CIf e a b) :: k) s)
    (At p (Run (if test then a else b) :: Close (save s) :: k) s)
| Stop p e c k s :
  typed_value bool (owner_name p) s e = Some false ->
  Step (At p (Run (CWhile e c) :: k) s) (At p k s)
| More p e c k s :
  typed_value bool (owner_name p) s e = Some true ->
  Step (At p (Run (CWhile e c) :: k) s)
    (At p (Run c :: Close (save s) :: Run (CWhile e c) :: k) s)
| Leave p f k s t :
  close f s = Some t ->
  Step (At p (Close f :: k) s) (At p k t)
| Call p dst q es rs k s args views start :
  values_of (owner_name p) s es = Some args ->
  checked_registers (references s) rs = Some views ->
  enter_proc q args views s = Some start ->
  Step (At p (Run (CCall dst q es rs) :: k) s)
    (At q (Run (proc_body q) :: Resume p dst (save s) :: k) start)
| Return q p dst f k s (x : proc_result q) middle t :
  typed_value (proc_result q) (owner_name q) s (proc_return q) = Some x ->
  restore f s = Some middle -> write_value (owner_name p) dst (Box x) middle = Some t ->
  Step (At q (Resume p dst f :: k) s) (At p k t)
| Finish p f s (x : proc_result p) t :
  typed_value (proc_result p) (owner_name p) s (proc_return p) = Some x ->
  restore f s = Some t ->
  Step (At p [Yield f] s) (Returned t (Box x)).

Inductive Steps : Config -> Config -> Prop :=
| Here x : Steps x x
| Next x y z : Step x y -> Steps y z -> Steps x z.

Definition Prefix p args views s := Steps (initial p args views s).

Definition Failed x :=
  match x with At _ _ _ => forall y, ~ Step x y | Returned _ _ => False end.

Lemma once x y : Step x y -> Steps x y.
Proof.
intro H; eapply Next; [exact H|constructor].
Qed.

Lemma append x y z : Steps x y -> Steps y z -> Steps x z.
Proof.
intro H; induction H; intro Htail; [exact Htail|].
eapply Next; [exact H|now apply IHSteps].
Qed.

(* The continuation below a terminating command is arbitrary. In particular
   it may belong to a caller that will never terminate. *)
Lemma command_steps o r c s t :
  Operational.Derives o r c s t ->
  forall p k, o = owner_name p -> Steps (At p (Run c :: k) s) (At p k t).
Proof.
intro D; induction D; intros u k E; try subst o.
- apply once; eapply Basic with (r := Atomic); reflexivity.
- apply once; eapply Basic with (r := Atomic); [reflexivity|exact H].
- apply once; eapply Basic with (r := Atomic); [reflexivity|].
  cbn [eval_route]; rewrite H; exact H0.
- apply once; eapply Basic with (r := OutcomeIndex i); [reflexivity|exact H].
- apply once; eapply Basic with (r := Atomic); [reflexivity|exact H].
- apply once; eapply Basic with (r := Atomic); [reflexivity|exact H].
- apply once; eapply Basic with (r := Atomic); [reflexivity|exact H].
- apply once; eapply Basic with (r := OutcomeIndex i); [reflexivity|exact H].
- eapply Next; [apply Sequence|].
  eapply append; [apply IHD1; reflexivity|apply IHD2; reflexivity].
- eapply Next; [apply Block|].
  eapply append; [apply IHD; reflexivity|apply once; apply Leave; exact H].
- eapply Next; [apply Test with (test := true); exact H|].
  eapply append; [apply IHD; reflexivity|apply once; apply Leave; exact H0].
- eapply Next; [apply Test with (test := false); exact H|].
  eapply append; [apply IHD; reflexivity|apply once; apply Leave; exact H0].
- apply once; now apply Stop.
- eapply Next; [now apply More|].
  eapply append; [apply IHD1; reflexivity|].
  eapply Next; [apply Leave; exact H0|apply IHD2; reflexivity].
- eapply Next; [eapply Call; [exact H|exact H0|exact H1]|].
  eapply append; [apply IHD; reflexivity|].
  apply once; eapply Return; [exact H2|exact H3|exact H4].
Qed.

Theorem run_prefix r p args views s t v :
  run_proc r p args views s = Some (t, v) ->
  Prefix p args views s (Returned t v).
Proof.
intro H; apply Operational.procedure_complete in H.
destruct H as [start done x returned Hin D Hx Hout].
unfold Prefix; eapply Next; [apply Enter; exact Hin|].
eapply append; [apply (command_steps _ _ _ _ _ D); reflexivity|].
apply once; eapply Finish; [exact Hx|exact Hout].
Qed.

(* A pending command can only call members of the actual caller's syntactic
   list. Returning across a Resume item changes the current procedure. *)
Definition calls_in (p : Proc) (c : Cmd) :=
  forall q, In q (calls c) -> DirectCall p q.

Fixpoint StackOK (root p : Proc) (k : list Task) : Prop :=
  match k with
  | [] => root = p
  | Run c :: rest => calls_in p c /\ StackOK root p rest
  | Resume u _ _ :: rest => DirectCall u p /\ StackOK root u rest
  | _ :: rest => StackOK root p rest
  end.

Definition Safe root x :=
  match x with At p k _ => StackOK root p k | Returned _ _ => True end.

Lemma own_body p : calls_in p (proc_body p).
Proof.
intros q H; exact H.
Qed.

Lemma calls_both p a b :
  (forall q, In q (calls a ++ calls b) -> DirectCall p q) ->
  calls_in p a /\ calls_in p b.
Proof.
intros H; split; intros q E; apply H; apply in_or_app; auto.
Qed.

Lemma preserve root x y : Step x y -> Safe root x -> Safe root y.
Proof.
intro H; destruct H; cbn [initial Safe StackOK].
- intro H0; split; [apply own_body|exact H0].
- tauto.
- intros [D Hk]; destruct (calls_both _ _ _ D); tauto.
- trivial.
- intros [D Hk]; destruct (calls_both _ _ _ D); destruct test; auto.
- tauto.
- intros [D Hk]; repeat split; assumption.
- trivial.
- intros [D Hk]; split; [apply own_body|].
  split; [apply D; now left|exact Hk].
- tauto.
- trivial.
Qed.

Lemma steps_safe root x y : Steps x y -> Safe root x -> Safe root y.
Proof.
intro H; induction H; intro Hx; [exact Hx|].
apply IHSteps; eapply preserve; eassumption.
Qed.

Theorem prefix_stack root args views s p k t :
  Prefix root args views s (At p k t) -> StackOK root p k.
Proof.
intro H; exact (steps_safe root _ _ H (Logic.eq_refl root)).
Qed.

(* The head of the edge list is the innermost call. Repeated procedures stay
   distinct positions, even when the two endpoints of an edge coincide. *)
Fixpoint edges p (k : list Task) : list (Proc * Proc) :=
  match k with
  | [] => []
  | Resume u _ _ :: rest => (u, p) :: edges u rest
  | _ :: rest => edges p rest
  end.

Inductive Path (root : Proc) : Proc -> list (Proc * Proc) -> Prop :=
| EmptyPath : Path root root []
| Extend p q es : Path root p es -> DirectCall p q -> Path root q ((p, q) :: es).

Lemma stack_path root p k :
  StackOK root p k -> Path root p (edges p k).
Proof.
revert p; induction k as [|task k IH]; intro p; cbn.
- intros <-; constructor.
- destruct task; cbn; try apply IH.
  + intros [_ Hk]; now apply IH.
  + intros [D Hk]; apply Extend; [now apply IH|exact D].
Qed.

Theorem active_path root args views s p k t :
  Prefix root args views s (At p k t) -> Path root p (edges p k).
Proof.
intro H; apply stack_path; eapply prefix_stack; exact H.
Qed.

(* This holds even at a call whose argument evaluation will fail. *)
Theorem call_edge root args views s p dst q es rs k t :
  Prefix root args views s (At p (Run (CCall dst q es rs) :: k) t) ->
  DirectCall p q /\ Path root p (edges p k).
Proof.
intro H; destruct (prefix_stack _ _ _ _ _ _ _ H) as [D Hk].
split; [apply D; now left|now apply stack_path].
Qed.

Lemma path_reach root p es : Path root p es -> CallReach root p.
Proof.
intro H; induction H; [constructor|].
eapply call_reach_trans; [exact IHPath|now apply call_reach_direct].
Qed.

Lemma member_edge root p es u v :
  Path root p es -> In (u, v) es -> CallReach root u /\ DirectCall u v.
Proof.
intro H; induction H; [contradiction|].
intros [E|Hin]; [inversion E; subst; split; [now apply (path_reach _ _ _ H)|assumption]
  |now apply IHPath].
Qed.

Lemma positive_call root u v : CallReach root u -> DirectCall u v -> CallChain root v.
Proof.
intro H; induction H; intro E; [now apply ChainDirect|].
eapply ChainStep; [exact H|now apply IHCallReach].
Qed.

Lemma inherit_audit permit root p :
  Audit permit root -> CallReach root p -> Audit permit p.
Proof.
intros H D q E; apply H; eapply call_reach_trans; eassumption.
Qed.

(* The direct restriction only applies to calls by a source. The reachable
   restriction uses a positive-length chain, never reflexivity alone. *)
Theorem direct_targets root p es S P q :
  Path root p es -> DirectTargets S P -> S root ->
  In (root, q) es -> target_admits P q.
Proof.
intros H D Hr E; exact (D root q Hr (proj2 (member_edge _ _ _ _ _ H E))).
Qed.

Theorem reachable_targets root p es S P u v :
  Path root p es -> ReachableTargets S P -> S root ->
  In (u, v) es -> target_admits P v.
Proof.
intros H D Hr E; destruct (member_edge _ _ _ _ _ H E) as [Hu Hv].
exact (D root v Hr (positive_call _ _ _ Hu Hv)).
Qed.

Theorem every_edge root p es S R u v :
  Path root p es -> EveryEdge S R -> S root -> In (u, v) es -> R u v.
Proof.
intros H D Hr E; destruct (member_edge _ _ _ _ _ H E) as [Hu Hv].
exact (D root u v Hr Hu Hv).
Qed.

Theorem audited_frames root p es permit u v :
  Path root p es -> Audit permit root -> In (u, v) es ->
  Audit permit u /\ Allowed permit u v /\ Audit permit v.
Proof.
intros H A E; destruct (member_edge _ _ _ _ _ H E) as [Hu Hv].
pose proof (inherit_audit _ _ _ A Hu) as Au.
split; [exact Au|now apply audited_call].
Qed.

Definition internal (edge : Proc * Proc) :=
  proc_owner (snd edge) = proc_owner (fst edge).

Lemma external_path root p es B q :
  Path root p es -> Forall internal es -> External p B q -> External root B q.
Proof.
intro H; induction H; [auto|].
intros Hi Hq; inversion Hi; subst.
apply IHPath; [assumption|eapply ExternalLocal; [exact H0|eassumption|exact Hq]].
Qed.

Theorem first_external root args views s p dst q es rs k t K :
  Prefix root args views s (At p (Run (CCall dst q es rs) :: k) t) ->
  Covers root K -> Forall internal (edges p k) ->
  proc_owner q <> proc_owner p -> K (proc_owner q) q.
Proof.
intros H C Hi Ho; destruct (call_edge _ _ _ _ _ _ _ _ _ _ _ H) as [E D].
apply C; eapply external_path; [exact D|exact Hi|now apply ExternalDirect].
Qed.

Theorem attempted_path root args views s p dst q es rs k t :
  Prefix root args views s (At p (Run (CCall dst q es rs) :: k) t) ->
  Path root q ((p, q) :: edges p k).
Proof.
intro H; destruct (call_edge _ _ _ _ _ _ _ _ _ _ _ H); now apply Extend.
Qed.

(* Reading a continuation backwards recovers a finite route for every normal
   return. No such requirement is imposed on an intermediate prefix. *)
Fixpoint completes p (k : list Task) s (t : State) (v : Value) : Prop :=
  match k with
  | [] => False
  | Begin args views :: _ => exists r, run_proc r p args views s = Some (t, v)
  | Run c :: rest =>
    exists r u, Operational.Derives (owner_name p) r c s u /\ completes p rest u t v
  | Close f :: rest =>
    exists u, close f s = Some u /\ completes p rest u t v
  | Resume caller dst f :: rest =>
    exists (x : proc_result p) m u,
      typed_value (proc_result p) (owner_name p) s (proc_return p) = Some x /\
      restore f s = Some m /\ write_value (owner_name caller) dst (Box x) m = Some u /\
      completes caller rest u t v
  | Yield f :: _ =>
    exists x : proc_result p,
      typed_value (proc_result p) (owner_name p) s (proc_return p) = Some x /\
      restore f s = Some t /\ v = Box x
  end.

Definition completion x t v :=
  match x with
  | At p k s => completes p k s t v
  | Returned u w => t = u /\ v = w
  end.

Lemma backward x y t v : Step x y -> completion y t v -> completion x t v.
Proof.
intro D; destruct D; cbn [completion completes initial].
- intros [r [u [D [x [Hx [Hr ->]]]]]]; exists r.
  apply Operational.procedure_sound; eapply Operational.ProcedureDone;
    [exact H|exact D|exact Hx|exact Hr].
- intro C; exists r, t0; split; [now apply Operational.derives_complete|exact C].
- intros [r [m [Da [r' [u [Db C]]]]]].
  exists (ThenDo r r'), u; split; [eapply Operational.StepSequence; eassumption|exact C].
- intros [r [m [D [u [Hu C]]]]].
  exists (Nested r), u; split; [eapply Operational.StepBlock; [exact D|exact Hu]|exact C].
- intros [r [m [D [u [Hu C]]]]].
  exists (Nested r), u; split; [|exact C].
  destruct test.
  + eapply Operational.StepIfTrue; [exact H|exact D|exact Hu].
  + eapply Operational.StepIfFalse; [exact H|exact D|exact Hu].
- intro C; exists Atomic, s; split; [now apply Operational.StepWhileStop|exact C].
- intros [r [m [D [mid [Hm [r' [u [D' C]]]]]]]].
  exists (ThenDo r r'), u; split; [|exact C].
  eapply Operational.StepWhileMore; [exact H|exact D|exact Hm|exact D'].
- intro C; exists t0; now split.
- intros [r [m [D [x [mid [u [Hx [Hm [Hu C]]]]]]]]].
  exists (Nested r), u; split; [|exact C].
  eapply Operational.StepCall;
    [exact H|exact H0|exact H1|exact D|exact Hx|exact Hm|exact Hu].
- intro C; exists x, middle, t0; auto.
- intros [-> ->]; exists x; auto.
Qed.

Theorem prefix_run p args views s t v :
  Prefix p args views s (Returned t v) ->
  exists r, run_proc r p args views s = Some (t, v).
Proof.
intro H.
assert (C : forall x y, Steps x y -> completion y t v -> completion x t v).
{
  intros x y D; induction D; intro K; [exact K|].
  eapply backward; [exact H0|now apply IHD].
}
exact (C _ _ H (conj Logic.eq_refl Logic.eq_refl)).
Qed.

Theorem returned_iff p args views s t v :
  Prefix p args views s (Returned t v) <->
  exists r, run_proc r p args views s = Some (t, v).
Proof.
split; [apply prefix_run|].
intros [r H]; exact (run_prefix r _ _ _ _ _ _ H).
Qed.

End Prefixes.
