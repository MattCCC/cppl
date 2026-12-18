(* Surviving nodes of both owners can remain at their original
   addresses. Erasure may change the traversal order of the heap. *)
From Stdlib Require Import List ZArith Lia Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxLogic NativeCxxFrames NativeCxxHeap
  NativeCxxHeapLogic NativeCxxRepresentation NativeCxxDepth NativeCxxMaps NativeKernelProgram
  NativeKernelOrderedTable NativeKernelOrderedTableRotate NativeKernelOrderedTableRemovePure
  NativeKernelOrderedTableRemoveErase NativeKernelOrderedTableEmplace
  NativeKernelOrderedTableStorage NativeKernelOrderedTableSteps NativeKernelOrderedTableHistory
  NativeKernelPlatforms NativeKernelOrderedTableKeys NativeKernelOrderedTableOutside.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope exec_scope.
Local Open Scope list_scope.

Lemma group_survivors : forall keep : list nat, NoDup keep ->
  forall ids, incl keep ids -> exists rest, Permutation ids (rest ++ keep).
Proof.
  intros keep Unique. induction Unique as [|i keep Fresh Tail IH]; intros ids Sub.
  - exists ids. rewrite app_nil_r. apply Permutation_refl.
  - destruct (in_split i ids (Sub _ (or_introl eq_refl))) as [l [r ->]].
    assert (Still : incl keep (l ++ r)).
    { intros j InKeep. specialize (Sub j (or_intror InKeep)).
      apply in_app_iff in Sub as [L|[Eq|R]]; apply in_app_iff; auto.
      subst j. contradiction. }
    destruct (IH _ Still) as [rest P]. exists rest.
    eapply Permutation_trans; [symmetry; apply Permutation_middle|].
    eapply Permutation_trans; [apply perm_skip; exact P|apply Permutation_middle].
Qed.

Lemma resident_subset : forall E tk tv f ids keep,
  resident E tk tv f ids -> NoDup keep -> incl keep ids ->
  resident E tk tv f keep.
Proof.
  intros E tk tv f ids keep [[bs [Placed L]] Big] Unique Sub.
  destruct (group_survivors _ Unique _ Sub) as [rest P].
  pose proof (Permutation_map f P) as Move. rewrite map_app in Move.
  split.
  - assert (D : disjoint (map f rest ++ map f keep)).
    { exists bs. split; [|exact L]. eapply Permutation_trans; [symmetry; exact Move|exact Placed]. }
    clear Move P. induction rest as [|i rest IH]; [exact D|].
    apply IH. exact (disjoint_tail _ _ D).
  - pose proof (Permutation_Forall Move Big) as Keep. now apply Forall_app in Keep.
Qed.

Lemma joint_survivors : forall E tk tv f t u last,
  resident E tk tv f (cells t ++ cells u) ->
  NoDup (cells last) -> incl (cells last) (cells t) ->
  resident E tk tv f (cells last ++ cells u).
Proof.
  intros E tk tv f t u last Placed One Sub.
  pose proof (placed_unique E tk tv _ (ex_intro _ f Placed)) as Both.
  apply nodup_app_iff in Both as [_ [Other Apart]].
  eapply resident_subset; [exact Placed| |now apply incl_app_app; [|apply incl_refl]].
  apply nodup_app_iff. split; [exact One|]. split; [exact Other|].
  intros z Member. exact (Apart z (Sub z Member)).
Qed.
