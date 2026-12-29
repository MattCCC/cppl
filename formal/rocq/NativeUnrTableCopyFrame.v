From Stdlib Require Import List ZArith Arith Bool Sorting.Permutation Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxSemantics NativeKernelProgram
  NativeKernelEncoding NativeKernelLinearState NativeKernelObjects NativeKernelOrderedTable
  NativeCxxValue NativeCxxMachine NativeCxxPlatform NativeUnrTarget
  NativeUnrLibrary NativeUnrMachine NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform NativeUnrKernelMembers
  NativeUnrBufferMachine NativeUnrTableMachine NativeUnrTableLogic NativeUnrTableTree NativeUnrTableStored
  NativeUnrSpecialSource NativeUnrSpecialCode NativeUnrTableProjection NativeUnrTableSubtractCopy NativeUnrTableStorage
  NativeUnrTableRouting NativeUnrTableChecking NativeUnrTableAllocation NativeUnrTableDonors
  NativeUnrTableCopyReceipt NativeUnrTableReceivers NativeUnrTableHeaderFrame.
From CppL Require NativeCxxLogic NativeCxxHeapLogic NativeUnrTableCopyRun NativeUnrTableSubtractRelease
  NativeUnrTableEnds NativeUnrTableParked NativeUnrTableClone NativeKernelOrderedTableCopy.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module CP := NativeUnrTableCopyRun.
Module OC := NativeKernelOrderedTableCopy.
Module C := NativeCxxLogic.

(* A successful copy owns only fresh nodes. Failure can advance the
   allocation counter but leaves every existing block untouched. *)
Definition added (B : state) (r : heap) :=
  C.extends (memory B) (memory (space r)) /\ next B <= next (space r) /\
  forall fresh, outgoing r = Some fresh -> forall a, In a (cells fresh) ->
    next B <= a < next (space r).

Lemma copy_storage : forall E r h l t, CP.copied E r h l = Some t -> added (blocks h) t.
Proof.
  intros E r h l t. unfold CP.copied,CP.evaluate.
  generalize (eq_refl (CP.argument h l)).
  generalize (CP.argument h l) at 2 3.
  intros parsed Eq. destruct parsed as [[[tr rs] x]|];[|discriminate].
  cbn [CP.evaluate_as].
  destruct (CP.argument_valid _ _ _ _ _ Eq) as [Get [Held Low]].
  destruct (NativeUnrTableParked.expression_object E h l tr rs x Get Held Low
    (fun v => TReturn (HVal v)) [TCaller take_header]) as
    (es & ns & y & Run & Safe & kept & result & -> & asked_for & Notes & Cost & Clock & Same & Later & Left).
  pose proof (table_run _ _ _ _ _ Run Safe ltac:(destruct result;exact I)) as Exec.
  unfold expression_left in Left.
  match type of Left with context [match ?r with _ => _ end] => destruct r as [err|] end.
  - destruct Left as (-> & Undo & Le).
    assert (Finish : truns E kernel_special (TUnwound err [TCaller take_header] kept)
      [Action Unwind;Action Unwind] [] (TStopped (Raised kept err))).
    { refine (TNext _ _ _ _ _ _ [] _ _ _);[reflexivity|].
      refine (TNext _ _ _ _ _ [] [] _ _ _);[reflexivity|constructor]. }
    pose proof (truns_trans _ _ _ _ _ _ _ _ _ Exec Finish) as All.
    rewrite (CP.last_state_exact _ _ _ _ _ All I). intro Copy. injection Copy as <-.
    unfold added. cbn [space outgoing]. rewrite Undo.
    split;[intros a v Read;exact Read|]. split;[exact Le|intros fresh Impossible;discriminate].
  - destruct Left as (fresh & extra & -> & Copy & Fresh & Shape & Names & Seq & Time).
    destruct (entered_header E kept fresh x) as (tail & Place).
    pose proof (truns_trans _ _ _ _ _ _ _ _ _ Exec Place) as Mid.
    set (q := next (blocks kept)).
    set (full := placed (table_object fresh) kept).
    assert (Finish : truns E kernel_special (ready_header full q)
      [Action Control] [] (TStopped (Returned full (HLoc (Slot (at_cell q)))))).
    { refine (TNext _ _ _ _ _ [] [] _ _ _);[reflexivity|constructor]. }
    pose proof (truns_trans _ _ _ _ _ _ _ _ _ Mid Finish) as All.
    rewrite (CP.last_state_exact _ _ _ _ _ All I).
    assert (Unique : NoDup (cells fresh)).
    { eapply Permutation_NoDup;[exact (OC.preorder_cells _)|]. rewrite Seq. apply seq_NoDup. }
    rewrite Seq in Names.
    assert (Bound : C.below (next (blocks kept)) (memory (blocks kept))).
    { rewrite Time,Shape.
      apply (NativeUnrTableClone.below_over (next (blocks h)));[exact Low|lia|].
      intros b In. exact (proj2 (NativeUnrTableClone.named _ _ _ _ Names In)). }
    pose proof (local_header _ _ _ Fresh Unique Bound) as (_ & _ & Table & _).
    cbn [CP.taken at_cell]. unfold full,q. rewrite (read_table_exact _ _ _ _ Table).
    intro Put. injection Put as <-.
    unfold added. cbn [space outgoing NativeUnrTableSubtractRelease.shed_header
      NativeUnrTableEnds.with_storage placed blocks memory next NativeCxxHeapLogic.drop].
    rewrite Nat.eqb_refl,Shape,Time. split.
    + intros a v Found. rewrite NativeUnrTableClone.lookup_over;[exact Found|].
      intro In. pose proof (Low _ _ Found). pose proof (NativeUnrTableClone.named _ _ _ _ Names In). lia.
    + split;[lia|]. intros other SameTree a In. injection SameTree as <-.
      apply (Permutation_in a (Permutation_sym (OC.preorder_cells _))) in In.
      rewrite Seq in In. apply in_seq in In. lia.
Qed.

Theorem prepared_storage : forall u v t,
  prepare u v = Some t ->
  C.extends (memory (space (fst u))) (memory (space t)) /\
  next (space (fst u)) <= next (space t).
Proof.
  intros * Prepared. unfold prepare in Prepared.
  destruct (copying u v) as [[[[[E src] p] x] ds]|].
  - destruct (source_spot _ _ _ _) as [[h l]|] eqn:Found;[|discriminate].
    rewrite <- (numbered_donor _ _ _ _ _ _ Found).
    destruct (copy_storage _ _ _ _ _ Prepared) as (More & Le & _). exact (conj More Le).
  - injection Prepared as <-. exact (conj (C.extends_refl _) (Nat.le_refl _)).
Qed.

(* This includes the donor itself and any expression in an unrelated
   values_ row. The client's memory is unchanged on both grant and refusal. *)
Theorem copy_frame : forall u v e t w E src p x ds,
  copying u v = Some (E,src,p,x,ds) -> stepP (u,v) = Some (e,(t,w)) ->
  let r := fst u in let after := fst t in
  C.extends (memory (space r)) (memory (space after)) /\
  (forall fresh, outgoing after = Some fresh -> forall a, In a (cells fresh) ->
     lookup a (memory (space r)) = None /\ next (space r) <= a < next (space after)) /\
  forall i cmd, C.below (next src) (memory src) -> attached i r cmd src ->
    attached i after cmd (State (memory src) (S (next src))).
Proof.
  intros * Active Step r after.
  destruct (acquire_prepared _ _ _ _ _ _ _ _ _ _ Active Step) as (_ & Prepared & _).
  pose proof (proj1 (prepared_storage _ _ _ Prepared)) as More.
  pose proof (prepared_headers _ _ _ Prepared) as Same.
  split;[exact More|]. split.
  - unfold prepare in Prepared. rewrite Active in Prepared.
    destruct (source_spot _ _ _ _) as [[h l]|] eqn:Spot;[|discriminate].
    destruct (copied_argument _ _ _ _ _ Prepared) as (tree & rs & z & _ & _ & Low).
    destruct (copy_storage _ _ _ _ _ Prepared) as (_ & _ & New).
    intros fresh Got a Here. unfold r. rewrite <- (numbered_donor _ _ _ _ _ _ Spot).
    pose proof (New _ Got _ Here) as Range. split;[|exact Range].
    destruct (lookup a (memory (blocks h))) as [c|] eqn:Read;[|reflexivity].
    exact (False_rect _ (Nat.lt_irrefl _ (Nat.lt_le_trans _ _ _ (Low _ _ Read) (proj1 Range)))).
  - intros i cmd Low Had.
    assert (Kept : forall q, root q < next src -> addresses after q = addresses r q).
    { intros. unfold addresses,after,r. now rewrite Same. }
    destruct cmd;try exact I.
    + intros z l y needs k0 Read Value Call.
      apply (copy_extended _ _ _ _ _ _ _ Low (C.extends_refl _) More Kept).
      exact (Had z l y needs k0 Read Value Call).
    + intros Mark Check. exact (linked_extended _ _ _ _ _ (S (next src)) _ _ _ Low
        (C.extends_refl _) More Kept (Had Mark Check)).
Qed.
