From Stdlib Require Import List ZArith Lia Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeCxxHeap
  NativeCxxHeapLogic NativeCxxRepresentation NativeCxxDepth NativeCxxMaps NativeKernelProgram
  NativeKernelFrameBuffer NativeKernelFrameBufferSteps NativeKernelFrameBufferHistory
  NativeKernelFrameBufferIsolation NativeKernelFrameBufferEdits NativeKernelFrameBufferSequence
  NativeKernelFrameBufferShared NativeKernelOrderedTable NativeKernelOrderedTableRotate
  NativeKernelOrderedTableRemovePure NativeKernelOrderedTableRemoveErase NativeKernelOrderedTableEmplace
  NativeKernelOrderedTableStorage NativeKernelOrderedTableSteps NativeKernelOrderedTableHistory
  NativeKernelPlatforms NativeKernelOrderedTableKeys NativeKernelOrderedTableOutside
  NativeKernelOrderedTableSurvivors NativeKernelOrderedTableBorrow
  NativeKernelContainerSeparation NativeKernelContainerOperations
  NativeKernelContainerHistory NativeKernelOrderedTableBorrowCases NativeKernelFrameBufferGrowth.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope exec_scope.
Local Open Scope list_scope.

(* Two owning tables with different nodes and one initially empty
   buffer, all in the same store. Only the allocator answer varies. *)
Definition choices_for (deny : bool) :=
  Choices (fun _ => 0) (fun _ wanted => wanted) (fun _ => false)
          (fun _ _ _ => deny) (fun _ => 0).

Definition mixed_platform deny := x86_64 Libstdcxx16 (fun _ => Footprint 8 3 ltac:(lia) ltac:(split; [lia|exists 1%Z; reflexivity])) (choices_for deny).
Definition key_ty := RInt (KU 32).
Definition sample deny f :=
  Arena (mixed_platform deny) key_ty (RInt (KI 128)) f index_domain natural_order index_less
    2 0 3 1 None 0 donor.
Definition source_start := State ((4, Cell 0 (frame None 0 0)) :: twin_heap) 5.
Definition model_start := State ((2, Cell 0 (VVec key_ty [])) :: twin_map) 3.
Definition one_buffer cap : buffers :=
  fun i => if Nat.eqb i 4 then Some (Buffer 2 key_ty [] cap) else None.

Lemma sample_order : forall deny f, valid_order (sample deny f).
Proof.
  intros. split; [exact index_steady|]. split; [exact index_order|].
  intros x [z [-> D]]. now constructor.
Qed.

Lemma sample_heap : forall deny,
  exists f, live (sample deny f) (one_buffer 0) 0 target source_start model_start.
Proof.
  intros deny. destruct twin_tables as [f [A [B [D [L R]]]]]. exists f.
  assert (Bound : below 5 (memory source_start)).
  { intros z v H. destruct z as [|[|[|[|[|z]]]]]; try lia. discriminate. }
  split.
  - split.
    + intros i j I. unfold one_buffer in I. destruct (Nat.eqb_spec i 4); [|discriminate].
      injection I as <-. subst i. eapply (empty_buffer _ _ _ _ _ 0 _ _ _ 0); reflexivity.
    + intros i j k l I J Ne. unfold one_buffer in I,J.
      destruct (Nat.eqb_spec i 4), (Nat.eqb_spec k 4); congruence.
  - split; [exact A|]. split; [exact B|]. split; [exact D|].
    destruct L as [TL _ DL _]. destruct R as [TR _ DR _]. split; constructor.
    + eapply table_frame; [exact TL|]. intros z [<-|[<-|[]]]; reflexivity.
    + exact Bound.
    + exact DL.
    + reflexivity.
    + eapply table_frame; [exact TR|]. intros z [<-|[<-|[]]]; reflexivity.
    + exact Bound.
    + exact DR.
    + reflexivity.
Qed.

Definition remove_key := RemoveBorrowed [(node_key 1, key32 3)].
Definition grow_buffer := CallBuffer 4 2 key_ty (Ensure 1).
Definition mixed_ops := [remove_key; ChangeBuffer grow_buffer; remove_key].
Definition grown_buffers := replace_buffer (one_buffer 0) 4 (Buffer 2 key_ty [] 1).

Lemma sample_remove : forall deny f bs, allowed (sample deny f) bs remove_key bs.
Proof. intros. constructor. intros x [<-|[]]. now left. Qed.

Lemma sample_grow : dispatch (one_buffer 0) grow_buffer grown_buffers.
Proof.
  apply (issue _ 4 (Buffer 2 key_ty [] 0) (Ensure 1) [] 1); [reflexivity|].
  apply ensure. reflexivity.
Qed.

Lemma sample_sequence : forall deny f,
  sequence_ok (sample deny f) (one_buffer 0) mixed_ops grown_buffers.
Proof.
  intros. eapply more; [apply sample_remove|]. eapply more; [apply buffer_op, sample_grow|].
  eapply more; [apply sample_remove|constructor].
Qed.

Example reject_receiver_key : forall deny f bs ds,
  ~ allowed (sample deny f) bs (RemoveBorrowed [(node_key 0, key32 3)]) ds.
Proof.
  intros deny f bs ds H. inversion H as [|? ? Incl]; subst.
  specialize (Incl _ (or_introl eq_refl)). destruct Incl as [Wrong|[]]. discriminate.
Qed.

Example reject_map_as_vector : forall deny f bs,
  live (sample deny f) bs 0 target source_start model_start ->
  forall i t xs cap, bs i <> Some (Buffer 0 t xs cap).
Proof.
  intros deny f bs [[Rep _] [_ [_ [_ [Left _]]]]] i t xs cap Eq.
  exact (separate_models _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Left (Rep i _ Eq) eq_refl).
Qed.
