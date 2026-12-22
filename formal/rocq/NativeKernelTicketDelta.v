(* Check every charge against the live pair at that donor position.
   External blocks can include the original source table and other
   objects. A repeated key needs no free space. *)
From Stdlib Require Import String List Sorting.Sorted ZArith Lia Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxSemantics NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxLogic NativeCxxFrames NativeCxxHeap
  NativeCxxHeapLogic NativeCxxRepresentation NativeKernelProgram NativeKernelFrameBuffer
  NativeKernelOrderedTable NativeKernelOrderedTableEqual NativeKernelOrderedTableRotate
  NativeKernelOrderedTableRemovePure NativeKernelOrderedTableRemoveErase
  NativeKernelOrderedTableStorage NativeKernelOrderedTableInsert NativeKernelOrderedTableEmplace
  NativeKernelOrderedTableSteps NativeKernelOrderedTableHistory NativeKernelOrderedTableKeys
  NativeKernelOrderedTableSurvivors NativeKernelOrderedTableBorrow NativeKernelSubscriptRows NativeKernelSubscriptStep NativeKernelSubscriptBorrow
  NativeKernelSubscriptWrite NativeKernelSubscriptReplay NativeKernelSubscriptPlacement NativeWideSource
  NativeCxxMaps NativeKernelOrderedTableOutside NativeKernelSubscriptSubtract
  NativeKernelOrderedTableHeights NativeKernelOrderedTableRemoveSuccessor
  NativeKernelObjects NativeKernelEncoding NativeKernelLinearState NativeKernelLinear NativeKernelSubscriptAllocation
  NativeKernelSubscriptOperands NativeKernelOrderedTableEnd NativeKernelSubtractEntry NativeKernelSubtractSchedule NativeKernelSubtractTraversal NativeKernelSubtractLoop
  NativeKernelInterface NativeKernelSubtractExits NativeKernelSubtractDiagnostic NativeKernelSubtractReporting NativeKernelSubtractAgreement
  NativeKernelOrderedTableCopy NativeKernelSubtractCopy.
From CppL Require Import NativeKernelSubtractResources NativeKernelSubtractOutcome.
From CppL Require Import NativeKernelNodeSearch NativeKernelNodePacking NativeKernelPhysicalNodes.
From CppL Require Import NativeKernelAutomaticSubtract NativeKernelImagePacking NativeKernelAllocationTickets NativeKernelAllocationState NativeKernelAllocationRetirement NativeKernelAllocationLog NativeKernelAllocationFrame NativeKernelNodeReservations NativeKernelGrantOwnership NativeKernelGrantUnwind NativeKernelGrantPrefix NativeKernelCellTickets.
From CppL Require Import NativeKernelTableInventory.
From CppL Require Import NativeKernelOpenInventory.
From CppL Require Import NativeKernelLoggedSubscript.
From CppL Require Import NativeKernelBookedEntry.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Open Scope exec_scope.

Definition refund heap lower reserve tag f t u i x last full actions :=
  replay_events heap actions = Some full /\
  two_tables full lower reserve tag f last u /\
  ((cells last = cells t /\ actions = []) \/
   (cells last = remove_at i (cells t) /\ nth_error (cells t) i = Some x /\
    actions = [DropBlock (tag x) (base (f x))] /\ retired full (tag x))).

Lemma keep_ticket : forall heap lower reserve tag f t u i x last,
  two_tables heap lower reserve tag f t u -> cells last = cells t ->
  refund heap lower reserve tag f t u i x last heap [].
Proof.
  intros * Frame Same. split;[reflexivity|]. split.
  - apply (two_reorder _ _ _ _ _ _ _ _ Frame). now rewrite Same.
  - left. now split.
Qed.

Lemma refund_ticket : forall heap lower reserve tag f t u i x last,
  two_tables heap lower reserve tag f t u ->
  nth_error (cells t) i = Some x -> cells last = remove_at i (cells t) ->
  exists full, refund heap lower reserve tag f t u i x last full [DropBlock (tag x) (base (f x))].
Proof.
  intros * Frame At Changed.
  destruct (two_remove _ _ _ _ _ _ _ _ _ _ Frame At Changed) as (full & Drop & Rest & Gone).
  exists full. split;[cbn [replay_events];now rewrite Drop|]. split;[exact Rest|].
  right. exact (conj Changed (conj At (conj eq_refl Gone))).
Qed.

Lemma refund_serial : forall heap lower reserve tag f t u i x last full actions,
  refund heap lower reserve tag f t u i x last full actions -> serial full = serial heap.
Proof.
  intros * [Steps [_ [[_ ->]|[_ [_ [-> _]]]]]];rewrite (serial_exact _ _ _ Steps);
    cbn [grant_count];lia.
Qed.

Theorem refund_size : forall heap lower reserve tag f t u i x last full actions,
  refund heap lower reserve tag f t u i x last full actions ->
  length (cells last) + length actions = length (cells t).
Proof.
  intros * [_ [_ [[-> ->]|[-> [At [-> _]]]]]].
  - cbn. lia.
  - pose proof (Permutation_length (remove_permutation _ _ _ _ At)) as Size.
    cbn [length] in *. lia.
Qed.

Definition settled_entry E a c b d h u R v y s w (done : bool) g t f :=
  below (next w) (memory w) /\ term_pair E f a c b d g h t u s w /\
  if done then rows t = enc_terms (subtract_row v y R) /\ rows_fit (subtract_row v y R)
  else exists x, nth_error (opened_rows R v) (below_count v R) = Some (v,x) /\
      in_kind (KI 128) (x-y) = false /\
      rows t = enc_terms (replace_at (below_count v R) (v,convert (KI 128) (x-y)) (opened_rows R v)).

Theorem settled_result : forall E a c b d h u R v y s w done g t f,
  settled_entry E a c b d h u R v y s w done g t f -> after_entry E a c b d h u R v y s w done.
Proof.
  intros * [Bound [Pair Result]]. split;[exact Bound|]. exists f,g,t. now split.
Qed.

Theorem paid_delta : forall E a c b d h u R v s w i z y f g t r heap lower reserve tag,
  nth_error (cells t) (below_count v R) = Some r -> rows t = enc_terms (opened_rows R v) ->
  below (next w) (memory w) -> term_pair E f a c b d g h t u s w ->
  two_tables heap lower reserve tag f t u ->
  increasing R -> rows_fit R -> fits_index v -> fits_wide y ->
  nth_error (cells u) i = Some z -> nth_error (rows u) i = Some (V_index v,wide y) ->
  exists s' w' done,
    ends (change_entry E (node_mapped r) (node_mapped z) (erase_entry E a z)) s (Returned s' done) /\
    ends (change_entry E (mapped_place c g (below_count v R)) (mapped_place d h i) (erase_index c v))
      w (Returned w' done) /\
    next s < next s' /\ next w' = S (S (next w)) /\
    exists g' last full actions,
      refund heap lower reserve tag f t u (below_count v R) r last full actions /\
      settled_entry E a c b d h u R v y s' w' done g' last f.
Proof.
  intros E a c b d h u R v [M n] [V m] i z y f g t r heap lower reserve tag
    At Rows Bound Pair Frame Inc Fit Iv Y C Donor.
  destruct (donor_reads _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Pair C Donor)
    as (_ & Read & Val & Borrow).
  destruct (old_entry R v Inc) as (x & X & Sub).
  assert (Row : nth_error (rows t) (below_count v R) = Some (V_index v,wide x)).
  { rewrite Rows. exact (nth_terms _ _ _ X). }
  pose proof (paired_subtract E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ y
    Pair Bound At Row (proj2 (wide_in_kind _) Y)) as Step.
  destruct Step as [[[M' n'] ok| | |] [Source Post]]; try contradiction.
  destruct Post as [Clock [-> [[ [V' m'] ok'| | |] [Checker Post]]]]; try contradiction.
  destruct Post as [Time [-> [BV [t' [xs [ys [Cells [Size [Old [New NewPair]]]]]]]]]].
  cbn [next memory] in Clock, Time, BV. subst n' m'.
  assert (Replace : forall e, xs ++ (V_index v,wide e) :: ys =
    enc_terms (replace_at (below_count v R) (v,e) (opened_rows R v))).
  { intros e. rewrite <- replace_terms, <- Rows, Old, <- Size. symmetry. apply replace_middle. }
  assert (Now : nth_error (cells t') (below_count v R) = Some r) by now rewrite Cells.
  pose proof NewPair as [_ [_ [_ [[T _ _ Map] _]]]].
  destruct (mapped_agreement _ _ _ _ _ _ _ _ _ _ _ _ _ T Now Map)
    as (k & value & J & Stored & Written).
  rewrite New, <- Size, nth_error_app2, Nat.sub_diag in J by lia.
  injection J as <- <-.
  destruct (in_kind (KI 128) (x-y)) eqn:Ok.
  2: { exists (State M' (S (S n))), (State V' (S (S m))), false.
       split; [eapply changed; [exact Read|exact Source|exists 0; reflexivity]|].
       split; [eapply changed; [exact Val|exact Checker|exists 0; reflexivity]|].
       split; [cbn [next]; lia|]. split; [reflexivity|].
       exists g,t',heap,[]. split;[exact (keep_ticket _ _ _ _ _ _ _ _ _ _ Frame Cells)|].
       split;[exact BV|]. split;[exact NewPair|].
       exists x. split; [exact X|]. split; [exact Ok|]. rewrite New. apply Replace. }
  rewrite (convert_in_kind _ _ Ok) in New, Stored, Written.
  assert (Updated : rows_fit (replace_at (below_count v R) (v,(x-y)%Z) (opened_rows R v))).
  { apply every_replace; [now apply opened_fit|]. split; [exact Iv|exact (proj1 (wide_in_kind _) Ok)]. }
  specialize (Sub y). destruct (Z.eqb (x-y) 0) eqn:Zero.
  - apply Z.eqb_eq in Zero. rewrite Zero in New, Stored, Written, Updated, Sub.
    pose proof (erase_zero E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      index_steady index_order scalar_key NewPair Borrow New) as Erase.
    destruct Erase as [[s retS| | |] [Run Post]]; try contradiction.
    destruct Post as [Later [_ Check]].
    pose proof (erase_bound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ NewPair BV Borrow New) as Safe.
    destruct (both_results _ _ _ _ _ Check Safe) as [[w retW| | |] [RunW Post]]; try contradiction.
    destruct Post as [[Time [_ [_ [last [Erased [Last Final]]]]]] Bw].
    exists s,w,true.
    split; [eapply changed; [exact Read|exact Source|eapply remove_delta; eassumption]|].
    split; [eapply changed; [exact Val|exact Checker|eapply remove_delta; eassumption]|].
    split; [cbn [next] in *; lia|]. split; [exact Time|].
    rewrite Size,Cells in Erased.
    destruct (refund_ticket _ _ _ _ _ _ _ _ _ _ Frame At Erased) as [full Paid].
    exists (S g),last,full,[DropBlock (tag r) (base (f r))].
    split;[exact Paid|]. split;[exact Bw|]. split;[exact Final|].
    rewrite Sub. split; [|now apply every_remove].
    rewrite Last, <- remove_terms, <- Replace, <- Size. symmetry. apply remove_at_mid.
  - exists (State M' (S (S n))), (State V' (S (S m))), true.
    split; [eapply changed; [exact Read|exact Source|eapply keep_delta; eassumption]|].
    split; [eapply changed; [exact Val|exact Checker|eapply keep_delta; eassumption]|].
    split; [cbn [next]; lia|]. split; [reflexivity|].
    exists g,t',heap,[]. split;[exact (keep_ticket _ _ _ _ _ _ _ _ _ _ Frame Cells)|].
    split;[exact BV|]. split;[exact NewPair|].
    rewrite Sub. split; [rewrite New; apply Replace|exact Updated].
Qed.
