(* The address carried by a live array is fixed for an entire
   invocation. On unwind the caller recovers the original arrays. *)
From Stdlib Require Import List ZArith Arith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelSourceDispatch NativeSourceOctets KernelEntry NativeObligations
  NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrAnswering NativeUnrScope
  NativeUnrBufferMachine NativeUnrBufferSource NativeUnrBufferLogic NativeUnrBufferJoin NativeUnrBufferSimple
  NativeUnrKernelMembers NativeUnrTableNames NativeUnrTableRouting.
From CppL Require NativeUnrFrameMembers NativeUnrFrameBlocks NativeUnrFrameFunding
  NativeUnrFrameExtents NativeUnrFrameCleanup NativeUnrFrameGrowth NativeUnrFrameAppend
  NativeUnrFrameStable NativeUnrIntegratedAllocation NativeUnrFrameRoute NativeUnrFrameHost
  NativeUnrTableSorted NativeUnrBufferReturn.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Module T := NativeUnrTableSorted.
Module D := NativeUnrFrameRoute.
Module U := NativeUnrIntegratedAllocation.
Module V := NativeUnrFrameMembers.
Module C := NativeUnrFrameCleanup.
Module G := NativeUnrFrameGrowth.
Module L := NativeUnrFrameAppend.
Module S := NativeUnrFrameStable.
Module Grant := NativeUnrFrameFunding.
Module X := NativeUnrFrameExtents.
Module Pointers := NativeUnrFrameBlocks.

Definition settled E f p :=
  match p with
  | H.PRunning _ _ _ h | H.PUnwound _ _ _ h => Pointers.backed E f h
  | H.PStopped _ => True
  | H.PInside _ _ => False
  end.

Definition completes bs f E tau m x :=
  forall gs ns o, bruns E (kernel_buffer E) x gs ns (BStopped o) ->
    Grant.funded bs f E tau m x gs ->
    forall e z, B.stepP (E,(tau,H.PInside m (BStopped o))) = Some (e,z) ->
      settled E f (snd (snd z)).

Local Abbreviation go s es E tau m := (V.resumed s es E tau m).
Local Abbreviation call j args k K own h := (H.Pending j args k K own h).
Local Abbreviation complete bs f E tau m := (completes bs f E tau m (B.started_at E m)).

Local Lemma agree : forall bs f s es E tau m gs e p,
  go s es E tau m gs e p ->
  (Grant.funded bs f E tau m (B.started_at E m) gs -> settled E f p) ->
  complete bs f E tau m.
Proof.
  intros * (_ & notes & x & Run & _ & Back & Same) Result fs ns o Actual Paid a z Exit.
  destruct (Same _ _ _ Actual) as [-> [_ ->]]. rewrite Back in Exit. injection Exit as <- <-.
  exact (Result Paid).
Qed.

Local Lemma unchanged : forall bs f s es E tau j args k K own h,
  let m := call j args k K own h in
  Pointers.backed E f h -> S.stable_at (go s es E tau m) E j args k K own h ->
  complete bs f E tau m.
Proof.
  intros bs f s es E tau j args k K own h m Fits (p & d & t & g & data & xs & cap & gs & u & _ & At & _ & _ & Preserved & Back).
  eapply agree; [exact Back|]. intros _. exact (X.stable _ _ _ _ _ _ _ _ _ _ _ _ Fits At Preserved).
Qed.

Local Lemma grow : forall bs f s es E tau args k K own h,
  let m := call 95 args k K own h in
  numbered h -> Pointers.backed E f h -> G.capacity_at (go s es E tau m) E args k K own h ->
  complete bs f E tau m.
Proof.
  intros bs f s es E tau args k K own h m Names Fits (p & v & t & g & data & xs & cap & gs & u & r & _ & At & Post & Back & _).
  eapply agree; [exact Back|]. intros Paid.
  destruct Back as (_ & ns & o & Run & _ & Exit & _).
  assert (Kept : Pointers.backed E f u).
  { refine (X.reserve E f h t _ g data xs cap _ gs u r ns Names Fits At Post
      (bruns_questions _ _ _ _ _ _ Run) _).
    refine (Grant.returned bs f E tau m gs ns o _ _ u Run Paid Exit _).
    destruct r; reflexivity. }
  destruct r; exact Kept.
Qed.

Local Lemma push : forall bs f s es E tau j args k K own h,
  let m := call j args k K own h in
  numbered h -> Pointers.backed E f h -> L.append_effect (go s es E tau m) E j args k K own h ->
  complete bs f E tau m.
Proof.
  intros bs f s es E tau j args k K own h m Names Fits (p & v & d & t & g & data & xs & cap & ns & c & rw & gs & ms & u & r &
    _ & _ & At & Arg & Run & Post & [Back _] & _).
  eapply agree; [exact Back|]. intros Paid.
  pose proof (X.append E f h own t _ g data xs cap d ns c rw ms u r Names Fits At Arg Post
    (Grant.issued _ _ _ _ _ _ _ _ _ Run Paid)) as Kept. destruct r; exact Kept.
Qed.

Lemma entering : forall sym s es bs f E tau j args k K own h,
  let m := call j args k K own h in
  start T.sorted_table source_octets sym s ->
  D.reached s es (E,(tau,H.PRunning (Invoke j args k) K own h)) ->
  join own j args = H.JMember -> numbered h -> Pointers.backed E f h ->
  complete bs f E tau m.
Proof.
  intros sym s es bs f E tau j args k K own h m Start Path J Names Fits. subst m.
  destruct (proj2 (proj2 (proj2 (V.calls _ _ _ _ _ _ _ _ _ _ _ Start Path))) J)
    as (_ & _ & Effect).
  destruct (Pos.eq_dec j 89) as [->|Ne].
  { exact (unchanged _ _ _ _ _ _ _ _ _ _ _ _ Fits (proj2 Effect)). }
  destruct (classified own j args Ne J) as [Shape|(mk & d & p & Kind & _)].
  - destruct Shape.
    + destruct Effect as (q & c & g & gs & _ & _ & _ & _ & _ & _ & Back).
      eapply agree; [exact Back|]. intros _. exact Fits.
    + destruct Effect as (q & t & g & data & xs & cap & gs & u & _ & Gone & _ & _ & Back).
      eapply agree; [exact Back|]. intros _. exact (X.disposed _ _ _ _ _ _ _ _ _ _ _ Fits Gone).
    + exact (unchanged _ _ _ _ _ _ _ _ _ _ _ _ Fits (proj2 Effect)).
    + exact (grow _ _ _ _ _ _ _ _ _ _ _ Names Fits Effect).
    + exact (push _ _ _ _ _ _ _ _ _ _ _ _ Names Fits Effect).
    + exact (push _ _ _ _ _ _ _ _ _ _ _ _ Names Fits Effect).
  - destruct Kind; exact (unchanged _ _ _ _ _ _ _ _ _ _ _ _ Fits (proj2 Effect)).
Qed.
