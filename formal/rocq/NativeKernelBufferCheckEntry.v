From Stdlib Require Import Permutation List ZArith Bool Lia.
From CppL Require Import Syntax NativeExecution NativeCxxPlatform NativeCxxSyntax NativeCxxSemantics NativeCxxValue NativeCxxInteger
  NativeCxxMachine NativeCxxLogic NativeCxxHeap NativeCxxHeapLogic NativeCxxRepresentation
  NativeKernelFrameBuffer NativeKernelFrameBufferSteps NativeWideSubtract NativeX86Wide NativeX86Linear NativeWideFrame.
From CppL Require Import NativeKernelBufferPointers.
From CppL Require Import NativeKernelImageStorage NativeKernelSubscriptAllocation NativeKernelBufferIndex.
From CppL Require Import NativeKernelBufferSearch NativeKernelBufferSource NativeKernelProgram.
From CppL Require Import NativeKernelBufferRange NativeKernelBufferHeader.
From CppL Require Import NativeKernelBufferResident.
From CppL Require Import NativeKernelBufferAccess NativeKernelFrameBufferShared.
From CppL Require Import NativeKernelBufferMapped.
From CppL Require Import NativeKernelBufferLedger NativeKernelFrameBufferContext NativeKernelObjects NativeKernelEncoding NativeKernelChecker.
From CppL Require Import NativeKernelBufferStacks.
From CppL Require Import NativeKernelTrees NativeKernelInterface NativeKernelFrameBufferHistory NativeKernelFrameBufferIsolation.
From CppL Require Import NativeKernelFrameBufferEdits NativeKernelFrameBufferSequence NativeKernelFrameBufferCopy NativeKernelPropositions.
From CppL Require Import NativeKernelCheckRefinement.
From CppL Require Import NativeKernelBufferStackAccess NativeKernelFrameBufferCheck NativeKernelBufferProjection.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* Preserve the allocator schedule chosen by the stack history and
   the whole postcondition for the subsequent captured check_under. *)
Local Opaque run_edits next_check checked_under stack_projection.
Definition ready_with_memory E ds L G H pc pd pl pa b c depth P e s V m cs :=
  exists events cl ca,
    chronological 4 (next s) events /\
    let policy := scheduled E (prefix_schedule m events) in
    wp (run_edits (checker_call E (prefix_schedule m events)) cs)
      (fun u _ => next u = m + length events /\
        together E s u (stacks pl pa G H cl ca) /\
        stack_projection E (memory s) G H cl ca /\
        stack_capacity_result E (memory s) G H cl ca /\
        proof_state ds L G H pc pd pl pa (memory u) (next u) /\
        wp (next_check policy pc pl pa b c pd depth)
          (fun t r => next u <= next t /\ framed (memory u) pl pa (locals_value G) (premises_value H) t /\
            checked_under ds L G H P e r)
          (fun t x => next u <= next t /\ disturbed (memory u) pl pa t /\ substitution_fails x) u)
      (fun _ _ => False) (State V m).

Theorem stacks_with_memory : forall E ds L G H pc pd pl pa V m cs G' H' b c depth P e,
  proof_state ds L G H pc pd pl pa V m ->
  fits_storage E binders (length G) -> fits_storage E hypotheses (length H) ->
  reaches pl pa G H cs G' H' -> every ty_fits G' -> every premise_fits H' ->
  gives V b (enc_of_prop P) -> prop_fits P -> away b pl pa ->
  gives V c (enc_evid e) -> fits_evid e -> away c pl pa -> (Z.of_nat depth < 4294967296)%Z ->
  wp (run_edits (source_call E) cs)
    (fun s _ => ready_with_memory E ds L G' H' pc pd pl pa b c depth P e s V m cs)
    (fun s d => exists last, NativeKernelFrameBufferShared.stopped E (initial_stacks pl pa G H) cs last 4 V m s d)
    (State (stack_heap G H) 4).
Proof.
  intros * State0 BL BA Path TG TH Goal FitP AwayP Evidence FitE AwayE Depth.
  eapply wp_mono;[exact (stacks_then_check E ds L G H pc pd pl pa V m cs G' H' b c depth P e
    State0 BL BA Path TG TH Goal FitP AwayP Evidence FitE AwayE Depth)| |].
  - intros s r (events & cl & ca & Time & Run).
    exists events,cl,ca. split;[exact Time|].
    eapply wp_mono;[exact Run| |].
    + intros u v [N [Together Rest]].
      exact (conj N (conj Together
        (conj (checked_projection E s u pl pa G' H' cl ca Together)
          (conj (capacity_result E s u pl pa G' H' cl ca Together) Rest)))).
    + intros u ex Bad. exact Bad.
  - intros s d Stopped. exact Stopped.
Qed.
