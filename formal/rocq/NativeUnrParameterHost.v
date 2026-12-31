(* Parameter delivery in the host reached after the caller's prefix.
   Changing an order keeps the same stack, heap and continuation. *)
From Stdlib Require Import List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxOrder NativeCxxOrderBridge NativeCxxSemantics
  NativeKernelProgram NativeSourceOctets KernelEntry NativeUnrTarget NativeUnrMachine
  NativeUnrHost NativeUnrClosed NativeUnrAdaptive NativeUnrPlatforms NativeUnrEveryPlatform
  NativeUnrAnswering NativeUnrBufferMachine NativeUnrBufferHost NativeUnrKernelMembers
  NativeUnrBufferEndpoint NativeUnrFreshHost NativeUnrIntegrated NativeUnrIntegratedOrder
  NativeUnrRun NativeUnrRealize NativeUnrArgumentPositions NativeUnrParameterOrder.
From CppL Require NativeUnrOrder NativeUnrMarks NativeUnrParameterDefaults NativeUnrBufferWholeUses
  NativeUnrBufferAccessDefaults NativeCxxSimpleCalls NativeUnrDeferredOrders.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Local Abbreviation evaluate := (T.eval kernel_names kernel_global kernel_layout kernel_tables kernel_marks).
Local Abbreviation call i sigma pi := (Calling point i sigma pi).
Local Abbreviation G prior := (integrated prior).

Lemma at_default : forall i f args rs,
  kernel_function i = Some f -> 2 <= List.length args ->
  modes_for (param_kinds kernel_tables) i args = None ->
  List.length rs = List.length args ->
  forall e ds, skipn (List.length rs) (fn_defaults f) = Some e :: ds ->
    NativeUnrParameterDefaults.default_delivery f rs e ds.
Proof.
  intros * Found Many Modes Len e ds Missing.
  pose proof (proj1 (NativeUnrBufferWholeUses.aligned_at _ _ _ _ _
    (proj1 (NativeUnrBufferAccessDefaults.ordinary_formals _ _ Found)))) as Aligned.
  pose proof (length_skipn (List.length rs) (fn_defaults f)) as Extra.
  rewrite Missing in Extra. cbn [List.length] in Extra.
  exact (NativeUnrParameterDefaults.remaining_default _ _ _ _ _ _
    Found ltac:(lia) Modes Len Missing).
Qed.

(* Instantiate the order proof on the actual dispatch command. Even if
   the machine needs no choice, the delivery rule holds for every
   permutation of the argument positions. The path in that case
   still starts the in-turn command at the original state. *)
Theorem reached_dispatch : forall prior i sigma pi es E rho K own h
    method j expressions sc ls c this ret,
  In (j,expressions) (sites method) ->
  let args := source_args ls expressions in
  2 <= List.length args ->
  let modes := modes_for (param_kinds kernel_tables) j args in
  modes = None ->
  let ws := T.roles_in (T.drops_self ls)
    (T.rests kernel_names kernel_global kernel_layout kernel_tables sc ls)
    (evaluate sc ls) expressions in
  let code := T.handed kernel_marks sc ls j expressions in
  let k := if method then T.call_member c j this else
    T.call (NativeUnrMarks.variant (NativeUnrMarks.mk_limit kernel_marks) j code) in
  let cmd := T.parameter_units kernel_layout kernel_marks
    (if method then None else T.conversion_code kernel_marks sc ls j expressions) modes ws k ret in
  start (G prior) source_octets (symbol i) (call i sigma pi) ->
  NativeUnrTarget.path (G prior) (call i sigma pi) es
    (Within point (E,(rho,PRunning cmd K own h))) ->
  exists f, table_lookup j kernel_functions = Some f /\ method = NativeUnrParameterOrder.member f /\
  forall order, Permutation order (indexed 0 ws) ->
  let pick := existsb L.spends ws in
  let select := L.interfere ws && (negb pick || (L.working ws <=? 1)) in
  let permutation := NativeUnrOrder.arrangement ws order k ret in
  let reached := if select then permutation else L.in_turn ws k ret in
  (exists t init label, let a := ordered_call i t in let s := call a init label in
    (forall n, select = false \/ pick = true \/ n <> next (client h) ->
               t n = turn (environment i) n) /\
    start (G prior) source_octets (symbol i) s /\
    completes (G prior) (NativeUnrEveryPlatform.answered a label) s /\
    NativeUnrTarget.path (G prior) s
      (if select then es ++ [if pick then NativeUnrTarget.Action Control else Tick] else es)
      (Within point (turning E t,
        ((if select && pick then fun n => rho (S n) else rho),
         PRunning reached K own (if select && negb pick then ticked h else h))))) /\
  if at_heap_level f then forall p, In p (fn_params f) -> is_reference (par_type p) = true
  else
    exists n, ordered (List.length ws) n (indexed 0 ws) = order /\
    (forall B env d s,
      let invoke := if method then call_member (kernel B) c j this else kernel B j in
      let us := map (NativeCxxSimpleCalls.argument_role kernel_names kernel_global
        kernel_layout B kernel_tables (kernel B) sc env) args in
      in_any_order n (prepared (value_unit B kernel_layout)
        (NativeUnrDeferredOrders.plan f args) us) invoke d s =
      in_any_order n us invoke d s) /\
    forall P : command -> Prop,
      P (Stuck Control) -> P (Stuck Integer) ->
      (forall pos e, nth_error args pos = Some e ->
        (forall p, nth_error (fn_params f) pos = Some p -> is_reference (par_type p) = true) ->
        forall cont, (forall r, P (cont r)) -> P (evaluate sc ls e cont)) ->
      (forall rs, List.length rs = List.length args ->
        positions (ready_at f args) 0 rs ->
        (forall e ds, skipn (List.length rs) (fn_defaults f) = Some e :: ds ->
          NativeUnrParameterDefaults.default_delivery f rs e ds) ->
        (forall B near depth, let C := kernel_at (choosing_as B) depth in
          realizes B kernel_enter kernel_open near
            ((if method then call_member C c j this else C j) (earlier f (fn_params f) rs))
            (k rs)) ->
        P (k rs ret)) ->
      P reached /\ P permutation.
Proof.
  intros prior i sigma pi es E rho K own h method j expressions sc ls c this ret
    Site args Many modes Modes ws code k cmd Start Path.
  destruct (dispatch_shape _ _ _ _ Site Many Modes) as (f & Look & Form & Case).
  exists f. split; [exact Look|]. split; [exact Form|].
  intros order Perm pick select permutation reached. split.
  - assert (Step : cmd =
       if select then (if pick then Arrange else Choose) (fun n => L.in_any_order n ws k ret)
       else L.in_turn ws k ret).
    { unfold cmd. rewrite Modes. cbn [T.parameter_units]. unfold select, pick, L.operands.
      destruct (L.interfere ws), (existsb L.spends ws), (L.working ws <=? 1); reflexivity. }
    rewrite Step in Path. unfold reached. destruct select.
    + destruct (NativeUnrIntegratedOrder.every_order prior _ _ _ _ _ _ _ _ _ _ ws k ret
        pick Start Path order Perm) as (t & init & label & Same & Begin & Done & Walk).
      exists t,init,label. cbv zeta. split.
      * intros n [Bad|Other]; [discriminate Bad|apply Same, Other].
      * split; [exact Begin|]. split; [exact Done|].
        unfold permutation. destruct pick; exact Walk.
    + destruct (reschedule prior _ _ _ _ _ _ _ _ _ _ Start Path (turn (environment i)) rho
        ltac:(intros; reflexivity)) as (init & label & Begin & Done & Walk & _).
      exists (turn (environment i)),init,label. exact (conj (fun _ _ => eq_refl) (conj Begin (conj Done Walk))).
  - destruct Case as [Found|[Heap Refs]]; [|now rewrite Heap].
    assert (Heap : at_heap_level f = false).
    { unfold kernel_function in Found. rewrite Look in Found.
      destruct (at_heap_level f); [discriminate Found|reflexivity]. }
    rewrite Heap.
    destruct (each_order_chosen _ _ _ Perm) as [n Chosen]. rewrite indexed_length in Chosen.
    exists n. split; [exact Chosen|]. split.
    { intros B env d s. rewrite Form.
      exact (NativeUnrDeferredOrders.same_call f args B sc env j Found Many Modes n c this d s). }
    intros P Fail Bad Other Done.
    pose proof (unplanned_positions _ _ _ _ _ Found Many Modes P Bad Other) as Deliver.
    assert (Last : forall rs, List.length rs = List.length ws ->
      positions (ready_at f args) 0 rs -> P (k rs ret)).
    { intros rs Len Ready. unfold ws in Len. rewrite roles_filter, length_map in Len.
      apply (Done rs Len Ready (at_default _ _ _ _ Found Many Modes Len)).
      intros B near depth. unfold k. rewrite Form.
      exact (deferred_entry _ _ _ _ Found Len Ready
        (eq_ind_r (fun n => 2 <= n) Many Len) B near depth c this code). }
    assert (Ordered : P permutation).
    { unfold permutation, NativeUnrOrder.arrangement. rewrite <- Chosen.
      exact (any_positions _ _ _ n ws k ret Fail Deliver Last). }
    split; [|exact Ordered]. unfold reached. destruct select; [exact Ordered|].
    exact (turn_positions _ _ _ ws 0 k ret Deliver Last).
Qed.
