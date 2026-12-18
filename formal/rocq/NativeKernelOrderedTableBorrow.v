(* Any subsequence of keys read by reference from the other table
   can be erased from the receiver. This is the erasure part of a
   traversal. No iterator into the receiver is carried across a write. *)
From Stdlib Require Import List ZArith Lia Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxLogic NativeCxxFrames NativeCxxHeap
  NativeCxxHeapLogic NativeCxxRepresentation NativeCxxDepth NativeCxxMaps NativeKernelProgram
  NativeKernelOrderedTable NativeKernelOrderedTableRotate NativeKernelOrderedTableRemovePure
  NativeKernelOrderedTableRemoveErase NativeKernelOrderedTableEmplace
  NativeKernelOrderedTableStorage NativeKernelOrderedTableSteps NativeKernelOrderedTableHistory
  NativeKernelPlatforms NativeKernelOrderedTableKeys NativeKernelOrderedTableOutside NativeKernelOrderedTableSurvivors.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope exec_scope.
Local Open Scope list_scope.

Definition paired_tables E tk tv f dom ltb a c b d o g h t u s v :=
  a <> b /\ c <> d /\
  resident E tk tv f (cells t ++ cells u) /\
  table_rep E tk tv f dom ltb a c o g t s v /\
  table_rep E tk tv f dom ltb b d o h u s v.

Theorem erase_borrowed : forall E tk tv f dom less ltb a c b d o g h t u M n V m args,
  steady less -> strict_weak dom less ltb ->
  (forall x, dom x -> native_key tk x) ->
  paired_tables E tk tv f dom ltb a c b d o g h t u (State M n) (State V m) ->
  incl args (borrowed_keys u) ->
  wp (run_keys (fun q => table_run E tk tv less tb_erase [RLoc (at_cell a); RLoc q]) (map fst args))
    (fun s results => n <= next s /\ touches (a :: cells t) M (memory s) /\
      wp (run_keys (map_erase kernel_layout less (at_cell c)) (map snd args))
        (fun v answers => next v = m /\ touches [c] V (memory v) /\
          exists bs last,
            length bs = length args /\ results = booleans bs /\ answers = counts bs /\
            length (rows last) + count_occ Bool.bool_dec bs true = length (rows t) /\
            incl (cells last) (cells t) /\
            paired_tables E tk tv f dom ltb a c b d o (g + count_occ Bool.bool_dec bs true) h last u s v /\
            Forall (external_key tk dom (memory s) a last) (borrowed_keys u))
        (fun _ _ => False) (State V m))
    (fun _ _ => False) (State M n).
Proof.
  intros E tk tv f dom less ltb a c b d o g h t u M n V m args St SW Typed
    [AB [CD [Placed [Left Right]]]] Sub.
  pose proof (source_table _ _ _ _ _ _ _ _ _ _ _ _ _ Left) as T.
  pose proof (source_table _ _ _ _ _ _ _ _ _ _ _ _ _ Right) as U.
  pose proof (owner_apart E tk tv _ _ _ _ _ _ _ T U (ex_intro _ f Placed) AB) as Apart.
  pose proof (borrowed_external _ _ _ _ _ _ _ _ U Apart Typed) as All.
  assert (Keys : Forall (external_key tk dom M a t) args).
  { apply Forall_forall. intros k Member. now apply Forall_forall with (x := k) in All; [|apply Sub]. }
  assert (Values : Forall (fun x => dom x /\ native_key tk x) (map snd args)).
  { apply Forall_forall. intros x I. apply in_map_iff in I as [[q y] [<- Found]].
    apply Forall_forall with (x := (q,y)) in Keys; [exact (proj2 (proj2 Keys))|exact Found]. }
  pose proof (erasures_outside _ _ _ _ _ _ _ SW _ Values _ _ _ m
    (checker_table _ _ _ _ _ _ _ _ _ _ _ _ _ Left) (table_keys _ _ _ _ _ T)) as Writes.
  eapply wp_mono; [exact (erase_history _ _ _ _ _ _ _ _ _ _ St SW args _ _ _ _ _ _ Left Keys)| |auto].
  intros s results [Time [Outside Run]]. split; [exact Time|]. split; [exact Outside|].
  eapply wp_mono; [exact (both_results _ _ _ _ _ Writes Run)| |auto].
  intros v answers [[Clock Frame] [bs [last [Len [Matches [Counts [Survive [Size Final]]]]]]]].
  split; [exact Clock|]. split; [exact Frame|]. exists bs, last.
  split; [exact Len|]. split; [exact Matches|]. split; [exact Counts|].
  split; [exact Size|]. split; [exact Survive|]. split.
  - split; [exact AB|]. split; [exact CD|]. split.
    + eapply joint_survivors; [exact Placed| |exact Survive].
      pose proof (table_owned _ _ _ _ _ (source_table _ _ _ _ _ _ _ _ _ _ _ _ _ Final)) as Unique.
      now inversion Unique.
    + split; [exact Final|]. eapply untouched_table; [exact Right|exact Apart|exact CD| |exact Outside|exact Frame].
      exact (source_bound _ _ _ _ _ _ _ _ _ _ _ _ _ Final).
  - exact (keys_kept _ _ _ _ _ _ _ _ All Outside Survive).
Qed.
