From Stdlib Require Import List ZArith Bool Lia.
From CppL Require Import NativeKernelOrderedTable NativeWideSubtract NativeX86Wide NativeX86Linear
  NativeWideMemory NativeKernelWalkLinks NativeKernelWalkDispatch NativeKernelWalkFrame
  NativeKernelWalkRowFrame NativeKernelWalkDecode NativeKernelWalkReplies.
From CppL Require Import NativeKernelWalkStep NativeKernelWalkCheck.
From CppL Require Import NativeKernelWalkServiceGuard.
Import ListNotations.
Local Open Scope Z_scope.

(* The memory reader exposes 64-bit words.  No hypothesis about the
   effects of the two library functions is needed to run the guard. *)
Record observation := Observe { returned : cpu; returned_words : data_words (mem returned) }.
Definition offers := table_request -> option observation.

Definition checked_services place t (offer : offers) : replies :=
  fun req =>
    match offer req with
    | None => None
    | Some obs =>
        if service_guard place t req (returned obs) then Some (returned obs) else None
    end.

Theorem checked_services_exact : forall place t offer req s,
  checked_services place t offer req = Some s <->
  (exists obs, offer req = Some obs /\ returned obs = s) /\ return_frame place t req s.
Proof.
  intros. unfold checked_services. destruct (offer req) as [obs|] eqn:O.
  - split.
    + destruct (service_guard place t req (returned obs)) eqn:E; [|discriminate].
      intros H. injection H as <-. split; [now exists obs|].
      exact (proj1 (service_guard_exact _ _ _ _ (returned_words obs)) E).
    + intros [[u [H S]] F]. injection H as <-. subst s.
      rewrite (proj2 (service_guard_exact _ _ _ _ (returned_words obs)) F). reflexivity.
  - split;[discriminate|]. intros [[u [H _]] _]. discriminate H.
Qed.

Theorem checked_services_framed : forall place t offer,
  framed_replies place t (checked_services place t offer).
Proof.
  intros place t offer req s H. exact (proj2 (proj1 (checked_services_exact _ _ _ _ _) H)).
Qed.

Theorem rejected_service : forall place t offer req,
  checked_services place t offer req = None <->
  offer req = None \/ exists obs, offer req = Some obs /\ ~return_frame place t req (returned obs).
Proof.
  intros. unfold checked_services. destruct (offer req) as [obs|];[|split;[intros _;left;reflexivity|reflexivity]].
  pose proof (service_guard_exact place t req _ (returned_words obs)) as E.
  destruct (service_guard place t req (returned obs)) eqn:G.
  - split;[discriminate|]. intros [H|[u [H Bad]]];[discriminate H|].
    injection H as <-. exact (False_rect _ (Bad (proj1 E eq_refl))).
  - split;[|reflexivity]. intros _. right. exists obs. split;[reflexivity|].
    intros Frame. pose proof (proj2 E Frame) as K. discriminate K.
Qed.

Theorem checked_services_agree : forall place t offer answer,
  (forall req, answer req = option_map returned (offer req)) ->
  framed_replies place t answer ->
  forall req, checked_services place t offer req = answer req.
Proof.
  intros * Raw F req. pose proof (Raw req) as R.
  destruct (answer req) as [s|] eqn:A.
  - apply checked_services_exact. split;[|exact (F req s A)].
    destruct (offer req) as [obs|];[|discriminate R].
    exists obs. split;[reflexivity|]. now injection R.
  - apply rejected_service. left. destruct (offer req); [discriminate R|reflexivity].
Qed.
