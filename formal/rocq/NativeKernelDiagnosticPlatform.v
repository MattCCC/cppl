(* Only the demand transfers to these example policies, not the compiled
   string layout. Allocation refusal remains arbitrary. *)
From Stdlib Require Import List String ZArith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxLogic NativeCxxPlatform
  NativeKernelPlatforms NativeKernelFrameBufferHistory NativeKernelSubtractDiagnostic
  NativeKernelDiagnosticCall NativeKernelSysvFrames NativeX86Wide NativeX86Entry.
Local Open Scope Z_scope.

Definition exact_capacity extra denied order :=
  Choices extra (fun _ wanted => wanted) (fun _ => false) denied order.

Lemma scheduled_request : forall lib other extra denied order f n site,
  let E := x86_64 lib other (exact_capacity extra denied order) in
  matching_text (scheduled E f) n site.
Proof.
  intros lib other extra denied order f n site E. unfold matching_text,capacity_for.
  cbn [scheduled NativeCxxPlatform.grown inline_text text_limit].
  destruct (snd (f n));destruct lib,site;vm_compute;repeat split;congruence.
Qed.

Theorem diagnostic_outcome : forall lib other extra denied order f site u s sc env M n,
  room_for_frames s -> regs u 4 = s -> below n M ->
  let E := scheduled (x86_64 lib other (exact_capacity extra denied order)) f in
  exists frame m,
    request_at (handler_pc site) u = Some frame /\ valid_request site u s frame /\
    (n < m)%nat /\
    let req := Request (file frame 7) 1 in
    demand_of E n (Text (String.length (detail site))) = Ask req /\
    if denied (fst (f n)) 0%nat req then
      m = S n /\ ends (diagnostic E sc env site) (State M n)
        (Raised (State M m) AllocationFailure)
    else ends (diagnostic E sc env site) (State M n)
        (Returned (State M m) (rejection site)).
Proof.
  intros * Room SP Fresh E.
  destruct (diagnostic_request site u s Room SP) as (frame & Run & Valid).
  pose proof (scheduled_request lib other extra denied order f n site) as Match.
  destruct (diagnostic_exact E sc env site M n Fresh) as (m & Later & End & Post).
  exists frame,m. split;[exact Run|]. split;[exact Valid|]. split;[exact Later|].
  rewrite (proj1 Valid). split;[exact (proj2 (text_demand_exact _ _ _) Match)|].
  rewrite (diagnostic_service E n site Match) in End,Post.
  unfold diagnostic_decision in End,Post.
  change (refuses E n 0) with (denied (fst (f n)) 0%nat) in End,Post.
  unfold requested_text in End,Post.
  destruct (denied (fst (f n)) 0%nat (Request (allocation_bytes site) 1));
    [exact (conj (proj1 Post) End)|exact End].
Qed.
