(* Counts at actual dispatch, before either successful growth or a
   refusal. Use the buffer and the allocator on this very prefix. *)
From Stdlib Require Import List ZArith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeCxxAddressSpace NativeKernelFrameBuffer NativeSourceOctets
  NativeUnrTarget NativeUnrMachine NativeUnrAnswering NativeUnrBufferMachine
  NativeUnrBufferHost NativeUnrBufferJoin NativeUnrBufferContracts NativeUnrBufferAnswers
  NativeUnrBufferSimple NativeUnrBufferPush NativeUnrBufferLength NativeUnrBufferEndpoint
  NativeUnrKernelMembers NativeUnrIntegrated.
Import ListNotations.
Local Open Scope nat_scope.

Theorem frame_length : forall prior f s es E sigma j args k K own h,
  let G := integrated prior in
  start G source_octets f s ->
  NativeUnrTarget.path G s es (Within point (E,(sigma,PRunning (Invoke j args k) K own h))) ->
  addressable E /\
  (join own j args = JMember -> (j = 95 \/ j = 96 \/ j = 97)%positive ->
   exists p a t g data xs cap,
     args = [RLoc p;a] /\ buffer_at E t (root p) g data xs cap h /\
     let n := if Pos.eqb j 95 then count_at own h a else S (length xs) in
     (Z.of_nat n <= max_size E t /\ Z.of_nat n <= max_frame (object_size E t))%Z).
Proof.
  intros prior f [i tau pi|z] es E sigma j args k K own h G Start Path;
    [|exact (False_rect _ (proj2 Start))].
  destruct (inside prior _ _ _ _ _ _ Start Path) as (gs & _ & _ & _ & _ & _ & [_ All] & W).
  destruct (All _ _ W) as (_ & d & View & _).
  split.
  { pose proof (proj1 View) as Eq. cbn [fst] in Eq. subst E. apply allocator_space. }
  intros Join Growth.
  assert (Ne : j <> 89%positive) by (destruct Growth as [->|[->| ->]]; discriminate).
  destruct (classified own j args Ne Join) as [Cases|(mk & deed & p & Kind & _)].
  - destruct Cases; try solve [destruct Growth as [Hj|[Hj|Hj]]; discriminate].
    all: first [pose proof (reserve_bound_at _ _ _ _ _ _ _ _ _ _ View Join) as Bound
               |pose proof (append_bound_at _ _ _ _ _ _ _ _ _ _ _ _ View Join ltac:(constructor)) as Bound].
    all: destruct Bound as (t & g & data & xs & cap & At & Le);
      do 2 eexists; exists t,g,data,xs,cap; split; [reflexivity|];
      exact (conj At (conj Le (valid_count_frame E t _ Le))).
  - destruct Kind; destruct Growth as [Hj|[Hj|Hj]]; discriminate.
Qed.
