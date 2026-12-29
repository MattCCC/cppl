(* detail::multiply has two wide arguments and one reference.
   The wrapped value reaches the designated object even on overflow. *)
From Stdlib Require Import List ZArith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxSemantics NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelLinearState
  NativeUnrTarget NativeUnrMachine NativeUnrLibrary NativeUnrTableLogic NativeUnrTableArguments
  NativeUnrTableClientPath NativeUnrTableRegistrationConstrain.
From CppL Require NativeCxxLogic NativeCxxInteger NativeKernelLinear.
Import BodySteps.
Import ListNotations.
Local Open Scope nat_scope.

Section Product.
Context {mode : path_mode}.

Lemma multiply_given : forall E M n a root_value old x y N rx ry,
  NativeCxxLogic.below n M -> fetch M (at_cell (root a)) = Some root_value ->
  nonvector root_value = true -> fetch M a = Some (V_wide old) ->
  NativeCxxLogic.gives M rx (V_wide x) -> NativeCxxLogic.gives M ry (V_wide y) ->
  fits_wide x -> fits_wide y ->
  assign false M a (V_wide (NativeCxxInteger.convert (KI 128) (x*y))) = Some N ->
  @table_path_in mode E 425 [rx;ry;RLoc a] (State M n) []
    (State N (S (S (S n)))) (Normal (RVal (VBool (NativeCxxInteger.in_kind (KI 128) (x*y))))).
Proof.
  intros * Low Root Plain Read Left Right X Y Put k K.
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Read Low) as Below.
  refine (passage_join E [] _ (Running (Begin (V_wide y) _) _ (born (V_wide x) (State M n))) _ _ _ _).
  { destruct rx as [vx|p|p], ry as [vy|q|q]; cbn [NativeCxxLogic.gives] in Left,Right;
      try contradiction; try subst vx; try subst vy.
    all: nested_call; expose_source; try (eapply pass_load; [exact Left|reflexivity|reflexivity|]; expose_source).
    all: rewrite (NativeCxxInteger.convert_in_kind _ _ (proj2 (NativeKernelLinear.wide_in_kind x) X)).
    all: apply pass_begin; expose_source.
    all: try (eapply pass_load; [cbn [born memory next]; rewrite NativeCxxLogic.fetch_there by
        exact (Nat.lt_neq _ _ (NativeCxxLogic.fetch_root _ _ _ _ Right Low)); exact Right|reflexivity|reflexivity|];
        expose_source).
    all: rewrite (NativeCxxInteger.convert_in_kind _ _ (proj2 (NativeKernelLinear.wide_in_kind y) Y)); apply resting. }
  apply pass_begin. expose_source. eapply pass_peek.
  { cbn [memory born next]. rewrite !NativeCxxLogic.fetch_there by lia. exact Read. }
  { reflexivity. }
  expose_source. apply pass_order. intro digit. cbv beta. triple_arguments.
  expose_source. eapply pass_load.
  { cbn [tick born memory next]. rewrite NativeCxxLogic.fetch_there by (cbn [root at_cell]; lia).
    exact (NativeCxxLogic.fetch_here _ _ _ [] _). }
  { reflexivity. } { reflexivity. }
  expose_source. eapply pass_load; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|].
  expose_source. eapply pass_peek.
  { cbn [tick born memory next]. rewrite !NativeCxxLogic.fetch_there by lia. exact Read. }
  { reflexivity. }
  expose_source. eapply pass_write.
  { cbn [tick born memory next root at_cell].
    rewrite !NativeCxxLogic.fetch_there by (cbn [root at_cell]; lia). exact Root. }
  { exact Plain. }
  { cbn [tick born memory next]. apply NativeCxxLogic.assign_there; [lia|].
    apply NativeCxxLogic.assign_there; [lia|exact Put]. }
  expose_source. apply pass_leave. expose_source. apply pass_leave.
  expose_source. step_control. destruct (NativeCxxInteger.in_kind (KI 128) (x*y)); apply resting.
Qed.

Lemma multiply_reference : forall E M n a root_value old x y N,
  NativeCxxLogic.below n M -> fetch M (at_cell (root a)) = Some root_value ->
  nonvector root_value = true -> fetch M a = Some (V_wide old) ->
  fits_wide x -> fits_wide y ->
  assign false M a (V_wide (NativeCxxInteger.convert (KI 128) (x*y))) = Some N ->
  @table_path_in mode E 425 [RVal (V_wide x);RVal (V_wide y);RLoc a] (State M n) []
    (State N (S (S (S n)))) (Normal (RVal (VBool (NativeCxxInteger.in_kind (KI 128) (x*y))))).
Proof.
  intros * Low Root Plain Read X Y Put.
  exact (multiply_given _ _ _ _ _ _ _ _ _ (RVal (V_wide x)) (RVal (V_wide y))
    Low Root Plain Read eq_refl eq_refl X Y Put).
Qed.

(* This is the common product temporary in scaled and contradiction. *)
Lemma multiply_local_given : forall E M n a x y rx ry,
  NativeCxxLogic.below n M -> a < n ->
  NativeCxxLogic.gives ((a,Cell 0 (V_wide 0)) :: M) rx (V_wide x) ->
  NativeCxxLogic.gives ((a,Cell 0 (V_wide 0)) :: M) ry (V_wide y) ->
  fits_wide x -> fits_wide y ->
  @table_path_in mode E 425 [rx;ry;RLoc (at_cell a)]
    (State ((a,Cell 0 (V_wide 0)) :: M) n) []
    (State ((a,Cell 0 (V_wide (NativeCxxInteger.convert (KI 128) (x*y)))) :: M) (S (S (S n))))
    (Normal (RVal (VBool (NativeCxxInteger.in_kind (KI 128) (x*y))))).
Proof.
  intros * Low A Left Right X Y.
  eapply (multiply_given E _ _ _ (V_wide 0) 0).
  - exact (NativeCxxLogic.below_cons _ _ _ _ Low A).
  - exact (NativeCxxLogic.fetch_here _ _ _ [] _).
  - reflexivity.
  - exact (NativeCxxLogic.fetch_here _ _ _ [] _).
  - exact Left.
  - exact Right.
  - exact X.
  - exact Y.
  - apply NativeCxxLogic.assign_here. reflexivity.
Qed.

Lemma multiply_local : forall E M n a x y,
  NativeCxxLogic.below n M -> a < n -> fits_wide x -> fits_wide y ->
  @table_path_in mode E 425 [RVal (V_wide x);RVal (V_wide y);RLoc (at_cell a)]
    (State ((a,Cell 0 (V_wide 0)) :: M) n) []
    (State ((a,Cell 0 (V_wide (NativeCxxInteger.convert (KI 128) (x*y)))) :: M) (S (S (S n))))
    (Normal (RVal (VBool (NativeCxxInteger.in_kind (KI 128) (x*y))))).
Proof.
  intros * Low A X Y.
  exact (multiply_local_given _ _ _ _ _ _ (RVal (V_wide x)) (RVal (V_wide y))
    Low A eq_refl eq_refl X Y).
Qed.

(* Preparing a pair of Wide parameters reads either input first. The
   reference argument is a place, unchanged in all six permutations. *)
Definition reads_wide (u : NativeUnrLibrary.operand) p :=
  forall k, NativeUnrLibrary.act u k =
    NativeUnrLibrary.into kernel_layout (RInt (KI 128)) (RLoc p) (fun v => k (RVal v)).

Lemma wide_argument : forall u p x k E s K rs dst,
  reads_wide u p -> fetch (memory s) p = Some (V_wide x) -> fits_wide x ->
  @passage_in mode E rs (Running (k (RVal (V_wide x))) K s) dst ->
  @passage_in mode E rs (Running (act u k) K s) dst.
Proof.
  intros * Eval Get Fit Next. rewrite Eval. expose_source.
  eapply pass_load; [exact Get|reflexivity|reflexivity|]. expose_source.
  rewrite (NativeCxxInteger.convert_in_kind _ _ (proj2 (NativeKernelLinear.wide_in_kind x) Fit)).
  exact Next.
Qed.

Lemma product_order : forall p q out x y A (l r dst : NativeUnrLibrary.operand)
    (fn : list rv -> NativeUnrLibrary.prog A) k E s K rs last,
  reads_wide l p -> reads_wide r q -> (forall h, NativeUnrLibrary.act dst h = h (RLoc out)) ->
  fetch (memory s) p = Some (V_wide x) -> fetch (memory s) q = Some (V_wide y) ->
  fits_wide x -> fits_wide y ->
  @passage_in mode E rs (Running (fn [RVal (V_wide x);RVal (V_wide y);RLoc out] k) K (tick s)) last ->
  @passage_in mode E rs (Running (Choose (fun i => NativeUnrLibrary.in_any_order i [l;r;dst] fn k)) K s) last.
Proof.
  intros * L R D First Second X Y Next. apply pass_order. intro n.
  assert (One : n mod 3 = 0 \/ n mod 3 = 1 \/ n mod 3 = 2)
    by (pose proof (Nat.mod_upper_bound n 3 ltac:(discriminate)); lia).
  assert (Two : n / 3 mod 2 = 0 \/ n / 3 mod 2 = 1)
    by (pose proof (Nat.mod_upper_bound (n/3) 2 ltac:(discriminate)); lia).
  unfold NativeUnrLibrary.in_any_order. cbn [map List.length NativeCxxOperands.indexed NativeCxxOperands.ordered].
  destruct One as [-> | [-> | ->]]; cbn [NativeCxxOperands.taken_out];
    destruct Two as [-> | ->]; rewrite Nat.mod_1_r;
    cbn [NativeCxxOperands.taken_out]; cbv beta iota delta [NativeUnrLibrary.each NativeUnrLibrary.sequel].
  all: repeat first [rewrite D | eapply (wide_argument l p x _ _ (tick s) _ _ _ L First X)
                               | eapply (wide_argument r q y _ _ (tick s) _ _ _ R Second Y)].
  all: exact Next.
Qed.
End Product.
