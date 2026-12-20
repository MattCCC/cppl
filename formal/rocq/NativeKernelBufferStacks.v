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
Import ListNotations.
Local Open Scope Z_scope.

(* Both stack objects exist before the first backing allocation.
   The second array must fit beside the first array and both headers. *)
Record stacks_image := StacksImage {
  local_data : option nat; local_start : Z;
  premise_data : option nat; premise_start : Z;
  stack_blocks : list NativeCxxRepresentation.block;
  stack_words : bank
}.

Definition project_stacks E M G H cl ca h g bs m :=
  match place_buffer E binders M 0 h cl (header_region g :: bs) with
  | None => None
  | Some (d,p,_) =>
    let held := stored_blocks E binders h d cl bs p in
    match place_buffer E hypotheses M 2 g ca held with
    | None => None
    | Some (f,q,blocks) =>
      let m' := header_set m h p (length (types_of G)) cl in
      Some (StacksImage d p f q blocks (header_set m' g q (length (assumptions_of H)) ca))
    end
  end.

Definition stacks_resident E M G H cl ca h g bs image :=
  let d := local_data image in let p := local_start image in
  let f := premise_data image in let q := premise_start image in
  let w := stack_words image in let live := stored_blocks E binders h d cl bs p in
  resident_buffer E binders M 0 d (types_of G) cl h p (header_region g :: bs) w /\
  resident_buffer E hypotheses M 2 f (assumptions_of H) ca g q live w /\
  stack_blocks image = stored_blocks E hypotheses g f ca live q /\
  disjoint (stack_blocks image).

Theorem projected_stacks : forall E s u pl pa G H cl ca h g bs m image,
  together E s u (stacks pl pa G H cl ca) ->
  header_fits h -> header_fits g -> disjoint (header_region h :: header_region g :: bs) ->
  data_words m -> project_stacks E (memory s) G H cl ca h g bs m = Some image ->
  stacks_resident E (memory s) G H cl ca h g bs image /\
  (exists i, lookup pl (memory u) = Some (Cell i (locals_value G))) /\
  (exists j, lookup pa (memory u) = Some (Cell j (premises_value H))).
Proof.
  intros * [Together Unique] FH FG D W Build.
  pose proof (Together 0%nat (Buffer pl binders (types_of G) cl) eq_refl) as L.
  pose proof (Together 2%nat (Buffer pa hypotheses (assumptions_of H) ca) eq_refl) as R.
  unfold project_stacks in Build.
  destruct (place_buffer E binders _ _ _ _ _) as [[[d p] old]|] eqn:Locals;[|discriminate Build].
  destruct (place_buffer E hypotheses _ _ _ _ _) as [[[f q] blocks]|] eqn:Premises;[|discriminate Build].
  injection Build as <-.
  destruct (represented_buffer E binders 0 pl s u (types_of G) cl d h _ p old m L FH D W Locals)
    as (First & Used & Good & V).
  rewrite Used in Good.
  pose proof (reserve_second_header _ _ _ _ _ _ _ _ Good) as D'.
  destruct (represented_buffer E hypotheses 2 pa s u (assumptions_of H) ca f g _ q blocks _ R FG D'
    (proj1 (proj2 (proj2 (proj2 First)))) Premises) as (Second & Ledger & Clear & U).
  split;[|exact (conj V U)].
  split.
  - exact (resident_kept _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ First (headers_checked _ _ _ D)
      (proj1 (proj2 (proj2 (proj2 Second))))).
  - exact (conj Second (conj Ledger Clear)).
Qed.

Theorem proof_stacks_resident : forall E ds L G H pc pd pl pa V next h g bs m image,
  proof_state ds L G H pc pd pl pa V next ->
  fits_storage E binders (length G) -> fits_storage E hypotheses (length H) ->
  header_fits h -> header_fits g -> disjoint (header_region h :: header_region g :: bs) ->
  data_words m ->
  project_stacks E (stack_heap G H) G H (length G) (length H) h g bs m = Some image ->
  stacks_resident E (stack_heap G H) G H (length G) (length H) h g bs image.
Proof.
  intros * ProofState LG LH FH FG D W Build.
  pose proof (stack_representation E ds L G H pc pd pl pa V next ProofState LG LH) as Together.
  exact (proj1 (projected_stacks E _ _ pl pa G H _ _ _ _ _ _ _ Together FH FG D W Build)).
Qed.
