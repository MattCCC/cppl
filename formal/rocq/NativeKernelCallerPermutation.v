(* Every permutation of a pairwise-independent group has the same
   replay result in any prefix and suffix of a caller history. *)
From Stdlib Require Import List Bool Arith Lia ZArith Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeCxxLogic NativeCxxFrames NativeCxxOperands NativeKernelCallerLifetime NativeKernelCallerHistory.
From CppL Require Import NativeKernelCallerInstruction NativeKernelCallerReplay.
From CppL Require Import NativeKernelCallerStackEffect NativeKernelCallerGenerations.
From CppL Require Import NativeKernelCallerExpiry.
From CppL Require Import NativeKernelBorrowWindow NativeKernelSlotReplacement NativeKernelSelectorReplacement NativeKernelPathReplacement NativeKernelPathOrder NativeKernelProjectionApart.
From CppL Require Import NativeKernelAssignProjection.
From CppL Require Import NativeKernelBorrowFrame NativeKernelProjectionExchange NativeKernelSelectorExchange NativeKernelWritableProjection NativeKernelPathExchange.
From CppL Require Import NativeKernelCallerExchange.
Import ListNotations.
Local Open Scope nat_scope.

Fixpoint reorderable_edits ops :=
  match ops with
  | [] => true
  | op::rest => forallb (independent_edits op) rest && reorderable_edits rest
  end.

Theorem independent_swap : forall s a b tail t,
  independent_edits a b = true ->
  replay_caller s (a::b::tail) = Some t -> replay_caller s (b::a::tail) = Some t.
Proof.
  intros * Apart Run. cbn [replay_caller] in *.
  destruct (caller_step s a) as [u|] eqn:One; [|discriminate].
  destruct (caller_step u b) as [v|] eqn:Two; [|discriminate].
  destruct (exchange_edits _ _ _ _ _ Apart One Two) as (other & First & Last).
  now rewrite First,Last.
Qed.

Theorem independent_swap_exact : forall s a b tail,
  independent_edits a b = true ->
  replay_caller s (a::b::tail) = replay_caller s (b::a::tail).
Proof.
  intros * Apart. destruct (replay_caller s (a::b::tail)) as [t|] eqn:Run.
  - symmetry. exact (independent_swap _ _ _ _ _ Apart Run).
  - destruct (replay_caller s (b::a::tail)) as [t|] eqn:Other; [|reflexivity].
    rewrite independent_symmetry in Apart. pose proof (independent_swap _ _ _ _ _ Apart Other).
    congruence.
Qed.

Theorem reorderable_edits_cons : forall x xs, reorderable_edits (x::xs) = true <->
  (forall y, In y xs -> independent_edits x y = true) /\ reorderable_edits xs = true.
Proof. intros. cbn [reorderable_edits]. now rewrite andb_true_iff,forallb_forall. Qed.

Theorem reorderable_edits_permutation : forall xs ys, Permutation xs ys ->
  reorderable_edits xs = true -> reorderable_edits ys = true.
Proof.
  intros xs ys Perm. induction Perm as [|x xs ys P IH|x y rest|xs ys zs One IH1 Two IH2].
  - auto.
  - rewrite !reorderable_edits_cons. intros [All Tail]. split;[|now apply IH].
    intros z Hit. apply All. exact (Permutation_in _ (Permutation_sym P) Hit).
  - cbn [reorderable_edits forallb]. rewrite !andb_true_iff.
    rewrite (independent_symmetry x y). tauto.
  - auto.
Qed.

Theorem replay_permutation : forall xs ys, Permutation xs ys ->
  reorderable_edits xs = true ->
  forall s suffix, replay_caller s (xs ++ suffix) = replay_caller s (ys ++ suffix).
Proof.
  intros xs ys Perm. induction Perm as [|x xs ys P IH|x y rest|xs ys zs One IH1 Two IH2];
    intros Ready s suffix.
  - reflexivity.
  - apply reorderable_edits_cons in Ready as [_ Tail]. cbn [app replay_caller].
    destruct (caller_step s x); [apply IH; exact Tail|reflexivity].
  - apply reorderable_edits_cons in Ready as [All Tail].
    apply independent_swap_exact. apply All. now left.
  - rewrite (IH1 Ready). exact (IH2 (reorderable_edits_permutation _ _ One Ready) s suffix).
Qed.

Theorem caller_permutation : forall xs ys, Permutation xs ys -> reorderable_edits xs = true ->
  forall s prefix suffix, replay_caller s (prefix ++ xs ++ suffix) =
    replay_caller s (prefix ++ ys ++ suffix).
Proof.
  intros * Perm Ready s prefix. revert s. induction prefix as [|op rest IH]; intros s suffix.
  - exact (replay_permutation _ _ Perm Ready s suffix).
  - cbn [app replay_caller]. destruct (caller_step s op); [apply IH|reflexivity].
Qed.

Theorem same_history_check : forall xs ys, Permutation xs ys -> reorderable_edits xs = true ->
  forall s prefix suffix t, check_history s (prefix ++ xs ++ suffix) t =
    check_history s (prefix ++ ys ++ suffix) t.
Proof. intros. unfold check_history. now rewrite (caller_permutation _ _ H H0). Qed.

Theorem reorderable_edits_cut : forall left right, reorderable_edits (left ++ right) = true <->
  reorderable_edits left = true /\ reorderable_edits right = true /\
  (forall a b, In a left -> In b right -> independent_edits a b = true).
Proof.
  induction left as [|x xs IH]; intros right.
  - cbn [app reorderable_edits In]. split; [intros Good;repeat split;auto;contradiction|tauto].
  - cbn [app]. rewrite !reorderable_edits_cons,IH. split.
    + intros [All [L [R Both]]]. split.
      * split;[|exact L]. intros y Hit. apply All. apply in_or_app. now left.
      * split; [exact R|]. intros a b [<-|Member] At.
        -- apply All. apply in_or_app. now right.
        -- exact (Both _ _ Member At).
    + intros [[Head L] [R Both]]. split.
      * intros y Hit. apply in_app_or in Hit as [Now|Later].
        -- exact (Head _ Now).
        -- exact (Both x y (or_introl eq_refl) Later).
      * split;[exact L|]. split; [exact R|]. intros a b Hit At.
        exact (Both _ _ (or_intror Hit) At).
Qed.
