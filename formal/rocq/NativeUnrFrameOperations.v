(* The physical effects of all calls and requests use the same invocation,
   including the caller's label and the member's saved continuation. *)
From Stdlib Require Import List ZArith Arith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeKernelSourceDispatch NativeSourceOctets KernelEntry NativeObligations
  NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform
  NativeUnrPlatforms NativeUnrScope NativeUnrAnswering NativeUnrKernelMembers
  NativeUnrBufferMachine NativeUnrBufferJoin NativeUnrTableRouting.
From CppL Require NativeUnrFrameAddresses NativeUnrFrameRoute NativeUnrFrameImages
  NativeUnrFrameMembers NativeUnrFrameScope NativeUnrFrameAcquire NativeUnrFrameRequests
  NativeUnrIntegratedExecution NativeUnrTableSorted.

Module T := NativeUnrTableSorted.
Module Q := NativeUnrTableRouting.
Local Abbreviation project := NativeUnrFrameAddresses.project.
Local Abbreviation G := T.sorted_table.
Local Abbreviation launch i init pi := (Calling Q.point i init pi).
Local Abbreviation reach s es E tau p := (NativeUnrFrameRoute.reached s es (E,(tau,p))).

Definition action i init pi es y (p : B.point) :=
  let s := launch i init pi in let E := fst p in let tau := fst (snd p) in
  match snd (snd p) with
  | H.PRunning (Acquire ds k) K own h =>
      NativeUnrFrameAcquire.serviced i init pi es y tau ds k K own h
  | H.PRunning (Invoke j args k) K own h =>
      NativeUnrIntegratedExecution.checked_growth (Within B.point p) /\
      join own j args <> H.JLacking /\ (j = 83%positive -> join own j args = H.JMember) /\
      (join own j args = H.JMember -> NativeUnrFrameMembers.execution s es E tau j args k K own h)
  | H.PInside m (BRunning cmd K h) =>
      NativeUnrFrameRequests.storage s es (environment i) tau m cmd K h
  | _ => True
  end.

Definition operations i init pi :=
  let s := launch i init pi in
  forall es y, NativeUnrTarget.path G s es (Within Q.point y) ->
    let p := project y in let E := fst p in let tau := fst (snd p) in
    E = allocator (environment i) /\ action i init pi es y p /\
    forall a r K own h,
      snd (snd p) = NativeUnrFrameScope.closing a r K own h -> own a = true ->
      NativeUnrFrameScope.finished (fun fs q => reach s fs E tau q) es E a r K own h.

Lemma all_steps : forall sym i init pi, start G source_octets sym (launch i init pi) ->
  at_entry G sym (launch i init pi) -> operations i init pi.
Proof.
  intros sym i init pi Start Entry. unfold operations.
  cbv zeta. intros es [u v] Path. pose (s := launch i init pi).
  pose proof (NativeUnrFrameImages.hardware _ _ _ _ _ _ Start Path) as Eq.
  destruct (project (u,v)) as [E [tau p]] eqn:Here.
  assert (At : reach s es E tau p) by (exists u,v; exact (conj Path Here)).
  split; [exact Eq|]. split.
  - destruct p as [cmd K own h| |m x|]; [destruct cmd| |destruct x|]; try exact I.
    + destruct (NativeUnrFrameAcquire.issue _ _ _ _ _ _ _ _ _ _ _ _ _ Start Path Here) as [_ Step].
      unfold NativeUnrFrameAcquire.reflects_request in Step.
      destruct (Q.prepare _ _) in Step; [exact Step|exact (False_rect _ (proj2 (proj2 Step) Entry))].
    + exact (NativeUnrFrameMembers.calls _ _ _ _ _ _ _ _ _ _ _ Start At).
    + destruct (NativeUnrFrameRequests.allocation _ _ _ _ _ _ _ _ _ Start At)
        as (j & seed & plan & Same & _ & Paid).
      injection Same as <- <- <-. exact Paid.
  - intros a r K own h Close Own. change (p = NativeUnrFrameScope.closing a r K own h) in Close.
    subst p. exact (NativeUnrFrameMembers.lifetime _ _ _ _ _ _ _ _ _ _ Start At Own).
Qed.
