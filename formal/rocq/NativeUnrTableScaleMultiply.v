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

Lemma multiply_given : forall E M n a root_value old x y N rx ry,
  NativeCxxLogic.below n M -> fetch M (at_cell (root a)) = Some root_value ->
  nonvector root_value = true -> fetch M a = Some (V_wide old) ->
  NativeCxxLogic.gives M rx (V_wide x) -> NativeCxxLogic.gives M ry (V_wide y) ->
  fits_wide x -> fits_wide y ->
  assign false M a (V_wide (NativeCxxInteger.convert (KI 128) (x*y))) = Some N ->
  table_path E 425 [rx;ry;RLoc a] (State M n) []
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
  table_path E 425 [RVal (V_wide x);RVal (V_wide y);RLoc a] (State M n) []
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
  table_path E 425 [rx;ry;RLoc (at_cell a)]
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
  table_path E 425 [RVal (V_wide x);RVal (V_wide y);RLoc (at_cell a)]
    (State ((a,Cell 0 (V_wide 0)) :: M) n) []
    (State ((a,Cell 0 (V_wide (NativeCxxInteger.convert (KI 128) (x*y)))) :: M) (S (S (S n))))
    (Normal (RVal (VBool (NativeCxxInteger.in_kind (KI 128) (x*y))))).
Proof.
  intros * Low A X Y.
  exact (multiply_local_given _ _ _ _ _ _ (RVal (V_wide x)) (RVal (V_wide y))
    Low A eq_refl eq_refl X Y).
Qed.
