(* No input histories, decoded table witnesses or disjointness
   hypotheses are needed after check_inputs. The computed trees are
   used for the replay. Allocation can still fail independently. *)
From Stdlib Require Import List ZArith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxLogic
  NativeKernelObjects NativeKernelLinearState NativeKernelLinear NativeKernelOrderedTable
  NativeKernelOrderedTableCopy NativeKernelCallerLifetime NativeKernelMemoryEntry
  NativeKernelImageStorage NativeKernelImageNodes NativeKernelSubtractCopy
  NativeKernelSubtractAgreement NativeKernelSubtractDecision NativeKernelNodeCapacity
  NativeKernelExpressionRead NativeKernelExpressionExit NativeKernelExpressionScan
  NativeKernelScannedSubtraction NativeKernelImageExecution NativeKernelPlacedSubtract
  NativeKernelSubtractionInputs.
Import ListNotations.
Local Open Scope nat_scope.

Lemma inputs_preserved : forall E low under im V m lhs rhs M n a b R x D y t u s,
  check_inputs E low under im V m lhs rhs M n a b = Some ((R,x),(D,y),(t,u)) ->
  memory s = V -> m <= next s ->
  check_inputs E low under im (memory s) (next s) lhs rhs M n a b =
    Some ((R,x),(D,y),(t,u)).
Proof.
  intros E low under im V m lhs rhs M n a b R x D y t u s Check Keep Later.
  rewrite Keep. apply check_inputs_exact. apply check_inputs_exact in Check as [Live H].
  split; [exact (stacked_later _ _ _ Live Later)|exact H].
Qed.

Theorem checked_execution : forall E low under im V m lhs rhs M n a b R x D y t u,
  check_inputs E low under im V m lhs rhs M n a b = Some ((R,x),(D,y),(t,u)) ->
  exists o, ends (builder_subtract E lhs rhs) (State V m) o /\
    (forall depth z, builder_subtract E lhs rhs depth (State V m) = Some z -> z = o) /\
    subtraction_exit E lhs rhs R D x y (State V m) o /\
    let s := exit_state (State V m) o in
    check_inputs E low under im (memory s) (next s) lhs rhs M n a b =
      Some ((R,x),(D,y),(t,u)).
Proof.
  intros E low under im V m lhs rhs M n a b R x D y t u Check.
  destruct (proj1 (check_inputs_exact _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) Check)
    as (Live & _ & _ & Scan & _).
  destruct (scan_operands_sound _ _ _ _ _ _ _ _ _ _ _ Scan)
    as [[L [FR [I X]]] [[H [FD [J Y]]] _]].
  destruct (live_subtraction V m E lhs rhs R D x y Live L H FR I X FD J Y)
    as (o & End & Unique & Exit).
  destruct (exit_storage _ _ _ _ _ _ _ _ _ Exit) as [Keep [Clock _]].
  exists o. split; [exact End|]. split; [exact Unique|]. split; [exact Exit|].
  exact (inputs_preserved _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Check Keep Clock).
Qed.

Definition replayed E im V m lhs rhs M n a b R x D y t u payload :=
  payload = enc_expression (subtract_rows D R) (x-y) /\
  (forall valuation, Linear.eval_e valuation (Linear.mkE (subtract_rows D R) (x-y)) =
    (Linear.eval_e valuation (Linear.mkE R x) - Linear.eval_e valuation (Linear.mkE D y))%Z) /\
  forall sc env, wp (copy_local E a)
    (fun s r => exists t',
      r = RVal (VObj s_table [(s_root,owner_of t')]) /\ copy_of t t' /\ rows t' = enc_terms R /\
      compared_copy E (before_donor lhs rhs R x) im sc env b u V m R D x y payload s t' /\
      (suffix_check E (allocations im) (length R) = true ->
       placed_run E (before_donor lhs rhs R x) im sc env b u V m R D x y payload s t'))
    (fun s e => memory s = M /\ only_allocation e) (State M n).

Theorem checked_replay : forall E low under im V m lhs rhs M n a b R x D y t u depth returned payload,
  check_inputs E low under im V m lhs rhs M n a b = Some ((R,x),(D,y),(t,u)) ->
  builder_subtract E lhs rhs depth (State V m) = Some (Returned returned (expression_success payload)) ->
  replayed E im V m lhs rhs M n a b R x D y t u payload.
Proof.
  intros E low under im V m lhs rhs M n a b R x D y t u depth returned payload Check Done.
  apply check_inputs_exact in Check as (Live & A & B & Scan & Ready & Bound & T & Rows & U & Donor & _).
  destruct (scanned_roots _ _ _ _ _ _ _ _ _ _ _ A B Scan) as [Image Left].
  destruct (scan_operands_sound _ _ _ _ _ _ _ _ _ _ _ Scan)
    as [[L [FR [I X]]] [[H [FD [J Y]]] _]].
  apply inspect_expression_exact in L, H.
  pose proof (completed_subtraction E lhs rhs _ depth _ Done) as End.
  pose proof (successful_image_subtraction E low under (before_donor lhs rhs R x) [] im) as Success.
  pose proof (fun sc env => Success sc env M n a b t u V m R D x y lhs rhs E returned payload
      Image Left Ready T U Bound Rows Donor (stacked_below _ _ Live) L H
      End) as Result.
  pose proof (captured_result E lhs rhs V m R D x y returned payload (stacked_below _ _ Live)
    L H FR I X FD J Y End) as Value.
  split; [exact (proj1 (proj2 (proj2 Value)))|].
  split; [exact (difference_value _ _ x y I J)|]. intros sc env.
  eapply wp_mono; [exact (proj2 (proj2 (proj2 (Result sc env))))| |].
  - intros s r (copy & Ret & Tree & Terms & Run). exists copy.
    split; [exact Ret|]. split; [exact Tree|]. split; [exact Terms|]. split; [exact Run|].
    intros Space. exact (place_before_copy _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Space Terms Run).
  - intros s e Bad. exact Bad.
Qed.
