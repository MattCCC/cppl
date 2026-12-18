(* Equal keys in different nodes. The first erase succeeds, the second
   misses. Both reads use the original reference in the other table. *)
From Stdlib Require Import List ZArith Lia Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxLogic NativeCxxFrames NativeCxxHeap
  NativeCxxHeapLogic NativeCxxRepresentation NativeCxxDepth NativeCxxMaps NativeKernelProgram
  NativeKernelOrderedTable NativeKernelOrderedTableRotate NativeKernelOrderedTableRemovePure
  NativeKernelOrderedTableRemoveErase NativeKernelOrderedTableEmplace
  NativeKernelOrderedTableStorage NativeKernelOrderedTableSteps NativeKernelOrderedTableHistory
  NativeKernelPlatforms NativeKernelOrderedTableKeys NativeKernelOrderedTableOutside NativeKernelOrderedTableSurvivors
  NativeKernelOrderedTableBorrow.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope exec_scope.
Local Open Scope list_scope.

Definition entry_tree z amount := Branch Leaf z (key32 3) (wide amount) 1 Leaf.
Definition target := entry_tree 0 30.
Definition donor := entry_tree 1 50.
Definition twin_heap :=
  [(3, Cell 0 (VObj s_table [(s_root, owner_of donor)]));
   (2, Cell 0 (VObj s_table [(s_root, owner_of target)]));
   (1, Cell 0 (node (key32 3) (wide 50) Leaf Leaf None 1));
   (0, Cell 0 (node (key32 3) (wide 30) Leaf Leaf None 1))].
Definition terms t := VMap None (RInt (KU 32)) (RInt (KI 128)) (rows t).
Definition twin_map := [(0, Cell 0 (terms target)); (1, Cell 0 (terms donor))].
Definition twin_rep f t u :=
  paired_tables gnu_example (RInt (KU 32)) (RInt (KI 128)) f index_domain index_less
    2 0 3 1 None 0 0 t u (State twin_heap 4) (State twin_map 2).

Lemma twin_tables : exists f, twin_rep f target donor.
Proof.
  destruct place_distinct_nodes as [f D]. exists f.
  assert (B : below 4 twin_heap).
  { intros z v H. destruct z as [|[|[|[|z]]]]; try lia. discriminate. }
  split; [discriminate|]. split; [discriminate|]. split; [exact D|].
  split; constructor; try exact B; try reflexivity.
  all: try solve [eapply resident_subset; [exact D|repeat constructor; cbn; intuition discriminate
                 |unfold incl; cbn; intuition congruence]].
  all: constructor.
  all: try solve [exists 0; reflexivity].
  all: try solve [split; [exists 0; reflexivity|split; exact I]].
  all: try solve [repeat constructor; cbn; intuition discriminate].
  all: try solve [constructor; [exists 3%Z; split; reflexivity|constructor]].
  all: vm_compute; intuition discriminate.
Qed.

(* Each tree on its own has a valid root and correct node links.
   They cannot both own the same allocation. *)
Definition aliased_heap :=
  [(3, Cell 0 (VObj s_table [(s_root, owner_of target)]));
   (2, Cell 0 (VObj s_table [(s_root, owner_of target)]));
   (0, Cell 0 (node (key32 3) (wide 30) Leaf Leaf None 1))].

Example shared_owner_excluded :
  table_holds index_domain index_less aliased_heap 2 target /\
  table_holds index_domain index_less aliased_heap 3 target /\
  forall f v, ~ paired_tables gnu_example (RInt (KU 32)) (RInt (KI 128)) f index_domain index_less
    2 0 3 1 None 0 0 target target (State aliased_heap 4) v.
Proof.
  assert (Alone : forall a, a = 2 \/ a = 3 -> table_holds index_domain index_less aliased_heap a target).
  { intros a [A|A]; subst a; constructor.
    all: try solve [exists 0; reflexivity].
    all: try solve [split; [exists 0; reflexivity|split; exact I]].
    all: try solve [repeat constructor; cbn; intuition discriminate].
    all: try solve [constructor; [exists 3%Z; split; reflexivity|constructor]].
    all: vm_compute; intuition discriminate. }
  split; [apply Alone; now left|]. split; [apply Alone; now right|].
  intros f v [_ [_ [Together _]]].
  exact (reject_shared_node _ _ _ 0 (ex_intro _ f Together)).
Qed.

Definition repeat_key := [(node_key 1, key32 3); (node_key 1, key32 3)].

Example repeated_borrow : wp
  (run_keys (fun q => table_run gnu_example (RInt (KU 32)) (RInt (KI 128)) natural_order
    tb_erase [RLoc (at_cell 2); RLoc q]) [node_key 1; node_key 1])
  (fun s results => results = booleans [true; false] /\
    table_holds index_domain index_less (memory s) 2 Leaf /\
    table_holds index_domain index_less (memory s) 3 donor /\
    fetch (memory s) (node_key 1) = Some (key32 3) /\
    fetch (memory s) (member (at_cell 1) s_row) = Some (VPair (key32 3) (wide 50)))
  (fun _ _ => False) (State twin_heap 4).
Proof.
  destruct twin_tables as [f Pair].
  assert (Keys : forall x, index_domain x -> native_key (RInt (KU 32)) x).
  { intros x [z [-> I]]. now constructor. }
  assert (Use : incl repeat_key (borrowed_keys donor)).
  { intros k [<-|[<-|[]]]; now left. }
  eapply wp_mono;
    [exact (erase_borrowed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ index_steady index_order Keys Pair Use)| |auto].
  intros s results [_ [Frame [[v answers| | |] [[n Run] Post]]]]; try contradiction.
  destruct Post as [_ [_ [bs [last [_ [-> [Counts [Len [_ [[_ [_ [_ [Left Right]]]] _]]]]]]]]]].
  specialize (Run n (Nat.le_refl n)).
  change (Some (Returned (State [(0, Cell 1 (terms Leaf)); (1, Cell 0 (terms donor))] 2)
    (counts [true; false])) = Some (Returned v answers)) in Run.
  injection Run as _ R. rewrite <- R in Counts.
  destruct bs as [|[|] [|[|] [|b bs]]]; try discriminate.
  split; [reflexivity|]. split.
  - change (length (rows last) + 1 = 1) in Len.
    assert (Empty : rows last = []) by (apply length_zero_iff_nil; lia).
    destruct last; [exact (source_table _ _ _ _ _ _ _ _ _ _ _ _ _ Left)|].
    cbn [rows] in Empty. apply app_eq_nil in Empty. destruct Empty as [_ Bad]. discriminate.
  - split; [exact (source_table _ _ _ _ _ _ _ _ _ _ _ _ _ Right)|].
    unfold fetch. cbn [root node_key member at_cell].
    rewrite Frame by (cbn; intuition discriminate). split; reflexivity.
Qed.
