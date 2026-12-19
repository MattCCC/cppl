(* Check the complete supplied caller stack, including objects before,
   between and after the arguments. Pass the original allocation list
   to placement, and all non-donor blocks to the subsequent replay. *)
From Stdlib Require Import List Arith Bool ZArith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxLogic
  NativeCxxRepresentation NativeKernelLinearState NativeKernelLinear NativeKernelOrderedTable
  NativeKernelOrderedTableCopy NativeKernelCallerLifetime NativeKernelMemoryEntry
  NativeKernelImageStorage NativeKernelImageNodes NativeKernelSubtractCopy
  NativeKernelSubtractAgreement NativeKernelSubtractDecision NativeKernelNodeCapacity
  NativeKernelExpressionRead NativeKernelExpressionExit NativeKernelExpressionScan
  NativeKernelScannedSubtraction NativeKernelImageExecution NativeKernelPlacedSubtract
  NativeKernelTablePairRead NativeKernelSubtractionInputs NativeKernelStackOwners
  NativeKernelStackOperands.
Import ListNotations.
Local Open Scope nat_scope.

Definition check_stack E low under im V m p q M n a b :=
  if live_check m V then
    match scan_stack E low under im V p q with
    | Some ((R,x),(D,y)) =>
      if forallb (accommodates E) (donor_blocks (before_cell (root q) V) im D) then
        option_map (fun trees => ((R,x),(D,y),trees))
          (read_pair (root p =? root q) M n a b R D)
      else None
    | None => None
    end
  else None.

Theorem check_stack_exact : forall E low under im V m p q M n a b R x D y t u,
  check_stack E low under im V m p q M n a b = Some ((R,x),(D,y),(t,u)) <->
  live (State V m) /\ scan_stack E low under im V p q = Some ((R,x),(D,y)) /\
  forallb (accommodates E) (donor_blocks (before_cell (root q) V) im D) = true /\
  pair_observation (root p =? root q) M n a b R D t u.
Proof.
  intros E low under im V m p q M n a b R x D y t u. unfold check_stack. split.
  - destruct (live_check _ _) eqn:Direct; [|discriminate].
    destruct (scan_stack _ _ _ _ _ _ _) as [[[L i] [H j]]|] eqn:Scan; [|discriminate].
    destruct (forallb _ _) eqn:Space; [|discriminate].
    destruct (read_pair _ _ _ _ _ _ _) as [[l r]|] eqn:Trees; [|discriminate].
    intros Check. injection Check as -> -> -> -> -> ->.
    split; [now apply live_check_exact|]. split; [reflexivity|]. split; [exact Space|].
    destruct (stack_operands _ _ _ _ _ _ _ _ _ _ _ Scan)
      as [_ [_ [[_ [Fit [I _]]] [_ [Good [J _]]]]]].
    exact (proj1 (read_pair_exact _ _ _ _ _ _ _ _ _ Fit I Good J) Trees).
  - intros (Live & Scan & Space & Pair).
    destruct (stack_operands _ _ _ _ _ _ _ _ _ _ _ Scan)
      as [_ [_ [[_ [Fit [I _]]] [_ [Good [J _]]]]]].
    rewrite (proj2 (live_check_exact _ _) Live), Scan, Space,
      (proj2 (read_pair_exact _ _ _ _ _ _ _ _ _ Fit I Good J) Pair).
    reflexivity.
Qed.

Theorem stack_execution : forall E low under im V m p q M n a b R x D y t u,
  check_stack E low under im V m p q M n a b = Some ((R,x),(D,y),(t,u)) ->
  exists o, ends (builder_subtract E (RLoc p) (RLoc q)) (State V m) o /\
    (forall depth z, builder_subtract E (RLoc p) (RLoc q) depth (State V m) = Some z -> z = o) /\
    subtraction_exit E (RLoc p) (RLoc q) R D x y (State V m) o /\
    let s := exit_state (State V m) o in
    check_stack E low under im (memory s) (next s) p q M n a b =
      Some ((R,x),(D,y),(t,u)).
Proof.
  intros E low under im V m p q M n a b R x D y t u Check.
  apply check_stack_exact in Check as (Live & Scan & Rest).
  destruct (stack_operands _ _ _ _ _ _ _ _ _ _ _ Scan)
    as [_ [_ [[L [FR [I X]]] [H [FD [J Y]]]]]].
  destruct (live_subtraction V m E (RLoc p) (RLoc q) R D x y Live L H FR I X FD J Y)
    as (o & End & Unique & Exit).
  destruct (exit_storage _ _ _ _ _ _ _ _ _ Exit) as [Keep [Clock _]].
  exists o. split; [exact End|]. split; [exact Unique|]. split; [exact Exit|].
  cbv zeta. rewrite Keep. apply check_stack_exact. split; [|exact (conj Scan Rest)].
  exact (stacked_later _ _ _ Live Clock).
Qed.

Theorem stack_replay : forall E low under im V m p q M n a b R x D y t u depth returned payload sc env,
  check_stack E low under im V m p q M n a b = Some ((R,x),(D,y),(t,u)) ->
  builder_subtract E (RLoc p) (RLoc q) depth (State V m) = Some (Returned returned (expression_success payload)) ->
  let pre := before_cell (root q) V in
  memory returned = V /\ m <= next returned /\
  payload = enc_expression (NativeKernelLinear.subtract_rows D R) (x-y) /\
  Forall2 (houses E) (flat_map stored (outside (root q) V)) (enclosing pre im D) /\
  wp (copy_local E a)
    (fun s r => exists t',
      r = RVal (VObj s_table [(s_root,owner_of t')]) /\ copy_of t t' /\ rows t' = enc_terms R /\
      compared_copy E pre im sc env b u V m R D x y payload s t' /\
      (suffix_check E (allocations im) (length R) = true ->
        placed_run E pre im sc env b u V m R D x y payload s t'))
    (fun s e => memory s = M /\ only_allocation e) (State M n).
Proof.
  intros E low under im V m p q M n a b R x D y t u depth returned payload sc env Check Done pre.
  apply check_stack_exact in Check as (Live & Scan & Ready & Bound & T & Rows & U & Donor & _).
  destruct (stack_operands _ _ _ _ _ _ _ _ _ _ _ Scan) as [Read [Left [[L _] [H _]]]].
  apply inspect_expression_exact in L, H.
  destruct (successful_image_subtraction E low under pre (after_cell (root q) V) im sc env
    M n a b t u V m R D x y (RLoc p) (RLoc q) E returned payload
    Read Left Ready T U Bound Rows Donor (stacked_below _ _ Live) L H
    (completed_subtraction _ _ _ _ _ _ Done)) as [Keep [Clock [Value Copy]]].
  split; [exact Keep|]. split; [exact Clock|]. split; [exact Value|].
  split; [exact (proj1 (stack_frame _ _ _ _ _ _ _ _ _ _ _ Scan))|].
  eapply wp_mono; [exact Copy| |].
  - intros s r (copy & Ret & Tree & Terms & Run). exists copy.
    split; [exact Ret|]. split; [exact Tree|]. split; [exact Terms|]. split; [exact Run|].
    intros Space. exact (place_before_copy _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Space Terms Run).
  - intros s e Bad. exact Bad.
Qed.
