From HB Require Import structures.
From mathcomp Require Import all_ssreflect.

(**md**************************************************************************)
(* # Interfaces for injective and surjective functions                        *)
(*                                                                            *)
(* HB function interfaces for injectivity, surjectivity, bijectivity, and     *)
(* involutions, connected to MathComp cancellation predicates.                *)
(*                                                                            *)
(*        {injection F -> G} == injective functions from F to G. The HB class *)
(*                              is Injection.                                 *)
(*              surjective f == existence of g with cancel g f                *)
(*       {surjection F -> G} == functions with a right inverse. The HB class  *)
(*                              is Surjection.                                *)
(*        {bijection F -> G} == injective and surjective functions. The HB    *)
(*                              class is Bijection.                           *)
(*            {involution F} == involutive endofunctions of F. The HB class   *)
(*                              is Involution.                                *)
(*              inj_surj_bij == injectivity and surjectivity imply MathComp   *)
(*                              bijectivity                                   *)
(*               isBijective == factory constructing the bijection interfaces *)
(*                                                                            *)
(* Involutions inherit injection and surjection instances.                    *)
(*                                                                            *)
(* ## Selected results                                                        *)
(*                                                                            *)
(*                 injf_card == finite pigeonhole principle, contrapositive:  *)
(*                              an injection F -> G gives #|F| <= #|G|.       *)
(*             injf_card_bij == finite pigeonhole corollary: an injection is  *)
(*                              bijective when #|G| <= #|F|.                  *)
(*              reindex_injf == reindex a commutative finite big operator by  *)
(*                              an injective endofunction                     *)
(*                                                                            *)
(* ## Sources                                                                 *)
(*                                                                            *)
(* T. Sundstrom, Mathematical Reasoning, Theorem 9.9 (pigeonhole):            *)
(* https://people.math.sc.edu/girardi/m300/book/Sundstrom2-1.pdf              *)
(******************************************************************************)

Set   Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Unset SsrOldRewriteGoalsOrder.

Reserved Notation "'{' 'injection' U '->' V '}'"
  (U at level 98, V at level 99, format "{ 'injection'  U  ->  V }").
Reserved Notation "'{' 'surjection' U '->' V '}'"
  (U at level 98, V at level 99, format "{ 'surjection'  U  ->  V }").
Reserved Notation "'{' 'bijection' U '->' V '}'"
  (U at level 98, V at level 99, format "{ 'bijection'  U  ->  V }").

HB.mixin Record isInjective (F G : Type) (f : G -> F) := {
  is_injective : injective f
}.

(* #[short(type="injection")] *)
HB.structure Definition Injection (F G : Type) :=
  {f of @isInjective F G f}.
Arguments is_injective [F G] s.

Module Export InjectionExports.
Notation "{ 'injection' F -> G }" := (Injection.type G%type F%type)
  : type_scope.
End InjectionExports.

Variant surjective (F G : Type) (f : G -> F) : Prop := 
  Surjective (g : F -> G) & cancel g f.
Arguments surjective {F G}.

HB.mixin Record isSurjective (F G : Type) (f : G -> F) := {
  is_surjective : surjective f
}.

(* #[short(type="surjection")] *)
HB.structure Definition Surjection (F G : Type) :=
  {f of @isSurjective F G f}.
Arguments is_surjective [F G] s.

Module Export SurjectionExports.
Notation "{ 'surjection' F -> G }" := (Surjection.type G%type F%type)
  : type_scope.
End SurjectionExports.

(* #[short(type="bijection")] *)
HB.structure Definition Bijection (F G : Type) :=
  {f of @isInjective F G f & @isSurjective F G f }.

Module Export BijectionExports.
Notation "{ 'bijection' F -> G }" := (Bijection.type G%type F%type)
  : type_scope.
End BijectionExports.

HB.mixin Record isInvolutive (F : Type) (f : F -> F) := {
  is_involutive : involutive f
}.

(* #[short(type="involution")] *)
HB.structure Definition Involution (F : Type) :=
  {f of @isInvolutive F f}.
Arguments is_involutive [F] s.

Module Export InvolutionExports.
Notation "{ 'involution' F }" := (Involution.type F%type)
  : type_scope.
End InvolutionExports.

Lemma can_surj (F G : Type) (f : G -> F) (g : F -> G) :
  cancel g f -> surjective f.
Proof. by exists g. Qed.

Lemma bij_surj (F G : Type) (f : G -> F) :
  bijective f -> surjective f.
Proof. by move=>[g _ /can_surj]. Qed.

Lemma bij_inj_surj (F G : Type) (f : G -> F) :
  bijective f -> (injective f /\ surjective f).
Proof. by move=>[g /can_inj + /can_surj]. Qed.

Lemma inj_surj_bij (F G : Type) (f : G -> F) :
  injective f -> surjective f -> bijective f.
Proof.
move=>P1 [] g Pg; exists g=>[|//].
by move=>x; apply/P1; rewrite Pg.
Qed.

Lemma is_bijective F G (f : {bijection F -> G}) : bijective f.
Proof. by case: f => f [] [] + [] /=; apply/inj_surj_bij. Qed.

HB.factory Record isBijective F G (f : G -> F) := {
  is_bijective : bijective f;
}.
HB.builders Context F G f of isBijective F G f.
  HB.instance Definition _ := isInjective.Build F G f (bij_inj is_bijective).
  HB.instance Definition _ := isSurjective.Build F G f (bij_surj is_bijective).
HB.end.

Lemma inv_surj F (f : F -> F) : involutive f -> surjective f.
Proof. by move=>/inv_bij/bij_surj. Qed.

#[non_forgetful_inheritance]
HB.instance Definition _ F (f : {involution F}) := 
  isInjective.Build F F f (inv_inj (is_involutive f)).

#[non_forgetful_inheritance]
HB.instance Definition _ F (f : {involution F}) := 
  isSurjective.Build F F f (inv_surj (is_involutive f)).

Lemma injf_eq (F G : eqType) (f : {injection F -> G}) : 
  forall x y : F, (f x == f y) = (x == y).
Proof. by apply/inj_eq/is_injective. Qed.

Lemma injf_card (F G : finType) (f : {injection F -> G}) :
  #|F| <= #|G|.
Proof. by apply/(leq_card _ (is_injective f)). Qed.

Lemma injf_image (F : finType) (G : eqType) (f : {injection F -> G}) :
  forall (A : {pred F}) (x : F), (f x \in [seq f x | x in A]) = (x \in A).
Proof. by apply/mem_image/is_injective. Qed.

Lemma injf_card_bij (F G : finType) (f : {injection F -> G}) : 
  #|G| <= #|F| -> bijective f.
Proof. by apply/inj_card_bij/is_injective. Qed.

Lemma reindex_injf R (op : SemiGroup.com_law R) (x : R)  (I : finType) 
  (h : {injection I -> I}) (P : pred I) (F : I -> R) :
    \big[op/x]_(i | P i) F i = \big[op/x]_(j | P (h j)) F (h j).
Proof. by apply/reindex_inj/is_injective. Qed.

Lemma injf_pre_image (F : finType) (G : eqType) (f : {injection F -> G}) :
  forall A : {pred F}, [preim f of [seq f x | x in A]] =i A.
Proof. by apply/pre_image/is_injective. Qed.

(* Lemma fpath_finv: forall [T : finType] [f : T -> T], injective f -> forall (x : T) (p : seq T), fpath (finv f) x p = fpath f (last x p) (rev (belast x p))
iinv_f: forall [T : finType] [T' : eqType] [f : T -> T'], injective f -> forall (x : T) (fTfx : f x \in [seq f x | x : T]), iinv fTfx = x
imset_trivIset: forall [T : finType] (P : {set {set T}}) [T' : finType] [f : T -> T'], injective f -> finset.trivIset [set [set f x | x in B : {set T}] | B in P] = finset.trivIset P
imset_disjoint: forall {aT rT : finType} {f : aT -> rT} {A B : {pred aT}}, injective f -> [disjoint [set f x | x in A] & [set f x | x in B]] = [disjoint A & B]
fbig_pred1_inj: forall [R : Type] [idx : R] [op : Monoid.com_law idx]  [I : choiceType] [T : eqType] [f : I -> R] [k : I -> T]    (d : {fset I}) (i : I), i \in d -> injective k -> \big[op/idx]_(j <- d | k j == k i) f j = f i
inj_card_onto: forall [T T' : finType] [f : T -> T'], injective f -> #|T'| <= #|T| -> forall y : T', y \in codom f
fcard_gt0P: forall [T : finType] [f : T -> T], injective f -> forall a : {pred T}, fclosed f a -> reflect (exists x : T, x \in a) (0 < fcard f a)
imset_partition: forall [T : finType] (P : {set {set T}}) (D : {set T})  [T' : finType] [f : T -> T'], injective f -> finset.partition [set [set f x | x in B : {set T}] | B in P]   [set f x | x in D] = finset.partition P D
image_iinv: forall [T : finType] [T' : eqType] [f : T -> T'], injective f -> forall (A : {pred T}) (y : T') (fTy : y \in codom f), (y \in [seq f x | x in A]) = (iinv fTy \in A)
card_preim: forall [T T' : finType] [f : T -> T'], injective f -> forall B : {pred T'}, #|[preim f of B]| = #|[predI codom f & B]|
fcard_gt1P: forall [T : finType] [f : T -> T], injective f -> forall A : {pred T}, fclosed f A -> reflect (exists2 x : T, x \in A & exists2 y : T, y \in A & ~~ fconnect f x y)   (1 < fcard f A)
mem_imfset2: forall (key : unit) [K T1 : choiceType] [T2 : T1 -> choiceType] [f : forall x : T1, T2 x -> K], let g := fun t : {x : T1 & T2 x} => f (tag t) (tagged t) in forall (p1 : finmempred T1) (p2 : forall x : T1, finmempred (T2 x))   [x : T1] (y : T2 x), injective g -> (f x y \in imfset2 key f p1 p2) = in_mem x p1 && in_mem y (p2 x)

map_inj_uniq:forall [T1 T2 : eqType] [f : T1 -> T2],injective f -> forall s : seq T1, uniq [seq f i | i <- s] = uniq s






HB.instance Definition _ := isInjective.Build _ _ _ double_inj.
HB.instance Definition _ := isInjective.Build _ _ _ succn_inj.
HB.instance Definition _ := isInjective.Build _ _ _ negb_inj.
HB.instance Definition _ n := isInjective.Build _ _ _ (@ord_inj n).
HB.instance Definition _ V := isInjective.Build _ _ _ (@GRing.oppr_inj V).
HB.instance Definition _ n := isInjective.Build _ _ _ (@rev_ord_inj n).
HB.instance Definition _ R := isInjective.Build _ _ GRing.inv (@GRing.invr_inj R).
HB.instance Definition _ T := isInjective.Build _ _ _ (@finset.setC_inj T).
HB.instance Definition _ T s := isInjective.Build _ _ _ (@rcons_injr T s).
HB.instance Definition _ v := isInjective.Build _ _ _ (@incr_nth_inj v).
HB.instance Definition _ n := isInjective.Build _ _ _ (@ord_pred_inj n).
HB.instance Definition _ T := isInjective.Build _ _ _ (@setC_inj T).
HB.instance Definition _ n := isInjective.Build _ _ _ (@ordS_inj n).
HB.instance Definition _ T := isInjective.Build _ _ _ (@fingroup.invg_inj T).
HB.instance Definition _ T := isInjective.Build _ _ _ (@set1_inj T).
HB.instance Definition _ n T := isInjective.Build _ _ _ (@rot_inj n T).
HB.instance Definition _ n T := isInjective.Build _ _ _ (@rotr_inj n T).
HB.instance Definition _ R := isInjective.Build _ _ _ (@polyC_inj R).
HB.instance Definition _ gT := isInjective.Build _ _ _ (@fingroup.group_inj gT).
HB.instance Definition _ T s := isInjective.Build _ _ _ (@perm.perm_inj T s).
HB.instance Definition _ R := isInjective.Build _ _ _ (@poly_inj R).
HB.instance Definition _ m n := isInjective.Build _ _ _ (@lshift_inj m n).
HB.instance Definition _ m n := isInjective.Build _ _ _ (@rshift_inj m n).
HB.instance Definition _ disp L := isInjective.Build _ _ _ (@Order.CTBDistrLatticeTheory.compl_inj disp L).
HB.instance Definition _ n h := isInjective.Build _ _ _ (@lift_inj n h).
HB.instance Definition _ R m n := isInjective.Build _ _ _ (@trmx_inj R m n).
HB.instance Definition _ C := isInjective.Build _ _ _ (@Num.Theory.sqrtC_inj C).
HB.instance Definition _ gT G := isInjective.Build _ _ _ (@fingroup.subg_inj gT G).
HB.instance Definition _ n1 n2 eq_n := isInjective.Build _ _ _ (@cast_ord_inj n1 n2 eq_n).
HB.instance Definition _ R := isInjective.Build _ _ _ (@intr_inj R).
HB.instance Definition _ K vT U := isInjective.Build _ _ _ (@subvs_inj K vT U).
HB.instance Definition _ R vT := isInjective.Build _ _ _ (@VectorInternalTheory.v2r_inj R vT).
HB.instance Definition _ R vT := isInjective.Build _ _ _ (@VectorInternalTheory.r2v_inj R vT).
HB.instance Definition _ F R f := isInjective.Build _ _ _ (@GRing.fmorph_inj F R f).
HB.instance Definition _ m n eq_m_n := isInjective.Build _ _ _ (@perm.cast_perm_inj m n eq_m_n).
HB.instance Definition _ T A := isInjective.Build _ _ _ (@enum_val_inj T A).
HB.instance Definition _ F R f := isInjective.Build _ _ _ (@map_poly_inj F R f).
HB.instance Definition _ T P sT := isInjective.Build _ _ _ (@val_inj T P sT).
HB.instance Definition _ T := isInjective.Build _ _ _ (@Some_inj T).
HB.instance Definition _ gT G H eqGH := isInjective.Build _ _ _ (@quotient.qisom_inj gT G H eqGH).
HB.instance Definition _ d T A := isInjective.Build _ _ _ (@Order.EnumVal.enum_val_inj d T A).
HB.instance Definition _ n p_ := isInjective.Build _ _ _ (@tagnat.rank_inj n p_).
HB.instance Definition _ n p_ := isInjective.Build _ _ _ (@tagnat.sig_inj n p_).
HB.instance Definition _ aT rT := isInjective.Build _ _ _ (@tfgraph_inj aT rT).
HB.instance Definition _ F m n A rkA := isInjective.Build _ _ _ (@fullrankfun_inj F m n A rkA).
HB.instance Definition _ aF rF f m n := isInjective.Build _ _ _ (@map_mx_inj aF rF f m n).
HB.instance Definition _ F m n A := isInjective.Build _ _ _ (@maxrankfun_inj F m n A).
HB.instance Definition _ T := isInjective.Build _ _ _ (@enum_rank_inj T).
HB.instance Definition _ d T := isInjective.Build _ _ _ (@Order.EnumVal.enum_rank_inj d T).
HB.instance Definition _ T1 T2 (f : {injection T1 -> T2}) :=
  isInjective.Build _ _ (map f) (inj_map (is_injective f)).
HB.instance Definition _ T1 T2 (f : {injection T1 -> T2}) :=
  isInjective.Build _ _ (omap f) (inj_omap (is_injective f)).
HB.instance Definition _ A B C (f : {injection B -> A}) (h : {injection C -> B}) :=
  isInjective.Build _ _ (f \o h) (inj_comp (is_injective f) (is_injective h)).
HB.instance Definition _ (T : finType) (f : {injection T -> T}) :=
  isBijective.Build _ _ (finv f) (finv_bij (is_injective f)).








HB.instance Definition _ R := isInjective.Build _ _ _ (@complexI R).

HB.instance Definition _ K := isInjective.Build _ _ _ (@fset1_inj K).
HB.instance Definition _ K A B AsubB := isInjective.Build _ _ _ (@fincl_inj K A B AsubB).


HB.instance Definition _ R := isInjective.Build _ _ _ (@expR_inj R).
HB.instance Definition _ T := isInjective.Build _ _ _ (@setC_inj T).
HB.instance Definition _ P T := isInjective.Build _ _ _ (@functions.set0fun_inj P T).
HB.instance Definition _ R := isInjective.Build _ _ _ (@expeR_inj R).
HB.instance Definition _ aT rT f := isInjective.Build _ _ _ (@functions.injT aT rT f).
HB.instance Definition _ R := isInjective.Build _ _ _ (@constructive_ereal.oppe_inj R).
HB.instance Definition _ T A B AB := isInjective.Build _ _ _ (@functions.subfun_inj T A B AB).
HB.instance Definition _ U V v A B := isInjective.Build _ _ _ (@functions.valLRfun_inj U V v A B).
HB.instance Definition _ R := isInjective.Build _ _ _ (@constructive_ereal.contract_inj R).
HB.instance Definition _ R := isInjective.Build _ _ _ (@constructive_ereal.contract_inj R).

HB.instance Definition _ K aT := isInjective.Build _ _ _ (@falgebra.amulr_inj K aT).
HB.instance Definition _ K aT := isInjective.Build _ _ _ (@falgebra.amull_inj K aT).
HB.instance Definition _ F L V := isInjective.Build _ _ _ (@galois.gal_repr_inj F L V).



finmap fingroup perm.
From mathcomp.classical Require Import boolp classical_sets.
From mathcomp.reals Require Import reals signed.
From mathcomp.analysis Require Import topology normedtype sequences exp.
(* From mathcomp.real_closed Require Import complex. *)
From quantum.external Require Import complex.
From mathcomp.real_closed Require Import mxtens.
(* several lemma in classical_sets and finset have the same name. *)


HB.instance Definition _ := isInjective.Build _ _ .
HB.instance Definition _ := isInjective.Build _ _ .
HB.instance Definition _ := isInjective.Build _ _ .
HB.instance Definition _ := isInjective.Build _ _ .
HB.instance Definition _ := isInjective.Build _ _ .
HB.instance Definition _ := isInjective.Build _ _ .
HB.instance Definition _ := isInjective.Build _ _ .
HB.instance Definition _ := isInjective.Build _ _ .
HB.instance Definition _ := isInjective.Build _ _ .
HB.instance Definition _ := isInjective.Build _ _ .
HB.instance Definition _ := isInjective.Build _ _ .
HB.instance Definition _ := isInjective.Build _ _ .
HB.instance Definition _ := isInjective.Build _ _ .
HB.instance Definition _ := isInjective.Build _ _ .
HB.instance Definition _ := isInjective.Build _ _ .
HB.instance Definition _ := isInjective.Build _ _ .
HB.instance Definition _ := isInjective.Build _ _ .
HB.instance Definition _ := isInjective.Build _ _ .
HB.instance Definition _ := isInjective.Build _ _ .
HB.instance Definition _ := isInjective.Build _ _ .
HB.instance Definition _ := isInjective.Build _ _ .
HB.instance Definition _ := isInjective.Build _ _ .
HB.instance Definition _ := isInjective.Build _ _ .
HB.instance Definition _ := isInjective.Build _ _ .
HB.instance Definition _ := isInjective.Build _ _ .
HB.instance Definition _ := isInjective.Build _ _ .
HB.instance Definition _ := isInjective.Build _ _ .
HB.instance Definition _ := isInjective.Build _ _ .
HB.instance Definition _ := isInjective.Build _ _ .
HB.instance Definition _ := isInjective.Build _ _ .
HB.instance Definition _ := isInjective.Build _ _ .
HB.instance Definition _ := isInjective.Build _ _ .
HB.instance Definition _ := isInjective.Build _ _ .
HB.instance Definition _ := isInjective.Build _ _ .
HB.instance Definition _ := isInjective.Build _ _ .
HB.instance Definition _ := isInjective.Build _ _ .
HB.instance Definition _ := isInjective.Build _ _ .
HB.instance Definition _ := isInjective.Build _ _ .
HB.instance Definition _ := isInjective.Build _ _ .
HB.instance Definition _ := isInjective.Build _ _ .
HB.instance Definition _ := isInjective.Build _ _ .
HB.instance Definition _ := isInjective.Build _ _ .
HB.instance Definition _ := isInjective.Build _ _ .
HB.instance Definition _ := isInjective.Build _ _ .
HB.instance Definition _ := isInjective.Build _ _ .
HB.instance Definition _ := isInjective.Build _ _ .
HB.instance Definition _ := isInjective.Build _ _ .
HB.instance Definition _ := isInjective.Build _ _ .
HB.instance Definition _ := isInjective.Build _ _ .
HB.instance Definition _ := isInjective.Build _ _ .
HB.instance Definition _ := isInjective.Build _ _ .
HB.instance Definition _ := isInjective.Build _ _ .
HB.instance Definition _ := isInjective.Build _ _ .
HB.instance Definition _ := isInjective.Build _ _ .
HB.instance Definition _ := isInjective.Build _ _ .
HB.instance Definition _ := isInjective.Build _ _ .
HB.instance Definition _ := isInjective.Build _ _ .
HB.instance Definition _ := isInjective.Build _ _ .
HB.instance Definition _ := isInjective.Build _ _ .
HB.instance Definition _ := isInjective.Build _ _ .


rcons_injl: forall {T : Type} (x : T), injective (rcons^~ x)
sqrn_inj: injective (expn^~ 2)


HB.instance Definition _ := isInjective.Build _ _ not not_inj.
HB.instance Definition _ := isInjective.Build _ _ is_true is_true_inj.
HB.instance Definition _ := isInjective.Build _ _ .
HB.instance Definition _ := isInjective.Build _ _ .
HB.instance Definition _ := isInjective.Build _ _ .
HB.instance Definition _ := isInjective.Build _ _ .
HB.instance Definition _ := isInjective.Build _ _ .
HB.instance Definition _ := isInjective.Build _ _ .
HB.instance Definition _ := isInjective.Build _ _ .



Section InjectionTheory.
Variable 


End InjectionTheory.

nonPropType
injectiveb

  HB.structure Definition RMorphism (R S : pzSemiRingType) :=
  {f of @isNmodMorphism R S f & isMonoidMorphism R S f}.

Check Injection.
Surjection
Bijection
Inj
Bij
Surj *)
