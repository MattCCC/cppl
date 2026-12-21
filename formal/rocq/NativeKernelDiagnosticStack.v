From Stdlib Require Import List ZArith Lia.
From CppL Require Import NativeWideSubtract NativeX86Wide NativeX86Linear NativeX86Image
  NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine NativeCxxLogic NativeX86Entry
  NativeKernelSysvInputs NativeKernelTablePrepared
  NativeX86Empty NativeX86Registers NativeX86Result NativeWideMemory NativeKernelOrderedTable
  NativeKernelSysvFrames NativeKernelSysvSetup NativeKernelSysvOperands
  NativeKernelSysvFrameProof NativeKernelSysvSimulator NativeKernelSysvDirect
  NativeKernelSysvReplayEntry NativeKernelSysvInvocationReplay NativeKernelSysvFollow
  NativeKernelWalkStep NativeKernelWalkLinks NativeKernelWalkFrame NativeKernelWalkClimb
  NativeKernelWalkChain NativeKernelWalkInorder NativeKernelWalkScan NativeKernelWalkRowExit
  NativeKernelWalkReplies NativeKernelWalkCycle NativeKernelWalkCyclePost
  NativeKernelWalkRoute NativeKernelWalkLoop NativeKernelWalkLoopStart NativeKernelWalkLoopBound
  NativeKernelWalkLoopFinish NativeKernelWalkMachine NativeKernelWalkMachineTotal
  NativeKernelWalkFullReport NativeKernelWalkPrefixState NativeKernelWalkTerminalExact
  NativeKernelWalkOffers NativeKernelWalkGuarded NativeKernelTableStarted
  NativeKernelDiagnosticCall NativeKernelDiagnosticText NativeKernelSubtractDiagnostic.
Import ListNotations.
Local Open Scope Z_scope.

Local Opaque run_cycle next_cursor replay_machine replay_subtraction.

(* A coefficient fault may follow any number of successful inserts and
   removals. Each intervening cursor step must also preserve rsp. *)
Lemma row_fault_stack : forall place t limit answer xs,
  framed_replies place t answer -> valid_route place t limit xs ->
  forall m r flag fuel visits pc u, linked_tree m place 0 t ->
  at_successor r (next_node xs None) ->
  run_loop answer limit fuel m (route_entry xs r flag) = Some (visits,RowErrorEdge pc u) ->
  pc = 442 /\ regs u 4 = r 4.
Proof.
  intros place t limit answer xs Frame. induction xs as [|p tail IH];
    intros Route m r flag fuel visits pc u Tree At Run.
  - change (route_entry [] r flag) with (AtInstruction 212 r flag) in Run.
    rewrite loop_constant in Run. discriminate.
  - change (r 15 = p) in At. subst p.
    change (route_entry (r 15::tail) r flag) with (AtInstruction 104 r flag) in Run.
    destruct fuel as [|k];[discriminate|]. cbn [run_loop] in Run.
    destruct (run_cycle answer m r) as [[req|ip v|n next]|] eqn:C;try discriminate.
    + injection Run as _ -> ->.
      destruct (cycle_exact _ _ _ _ _ _ Frame Tree C) as (Pc & s & Reply & Row & _).
      destruct (service_insert _ _ _ _ _ _ Frame Tree Reply) as ([Words _] & [[_ [Stack _]] _] & _).
      destruct (proj2 (row_output _ _ Words Row)) as [[_ [_ Keep]] _].
      split;[exact Pc|]. exact (eq_trans (Keep 4 ltac:(lia) ltac:(lia)) Stack).
    + destruct (route_step _ _ _ _ _ _ _ _ _ _ Tree Frame Route eq_refl C)
        as (v & g & Next & Hit & _ & SP & _).
      rewrite Next in Run.
      destruct (run_loop answer limit k n (AtInstruction (destination_pc (next_node tail None)) v g))
        as [[ys exit]|] eqn:Step;[|discriminate].
      injection Run as _ ->.
      destruct (cycle_exact _ _ _ _ _ _ Frame Tree C) as [_ [_ Saved]].
      destruct (IH (route_tail _ _ _ _ _ Route) n v g k ys pc u
        (links_frame _ _ _ _ _ Tree Saved) Hit Step) as [Pc Stack].
      exact (conj Pc (eq_trans Stack SP)).
Qed.

Definition fault_stack s last :=
  match last with
  | CoefficientStop pc u => pc = handler_pc Coefficient /\ regs u 4 = s
  | ConstantStop (TakenOverflow pc u) => pc = handler_pc Constant /\ regs u 4 = s
  | _ => True
  end.

Theorem subtraction_stack : forall s x y dst tls m r place t answer limit fuel visits last,
  entry_tree s x y dst tls m r place t -> framed_replies place t answer ->
  m x = 0 -> (cursor_bound t 3 <= limit)%nat ->
  replay_subtraction tls answer limit fuel (caller_frame s x y dst m r) = Some (visits,last) ->
  fault_stack s last.
Proof.
  intros * Entry Frame X Bound Run. pose proof Entry as (P & M & R & G & Root & T & Clear).
  destruct (Z.eq_dec (m y) 0) as [Y|Y].
  - destruct (empty_replay _ _ _ _ _ _ _ P M R G X Y) as (exit & Fast & _).
    rewrite (replay_direct_exit _ _ _ _ _ _ Fast) in Run. injection Run as _ <-.
    destruct exit as [pc u|];[|exact I].
    destruct (replay_observed _ _ _ _ _ _ _ _ Fast) as (v & w & Call & Copy).
    destruct (trace_copy_ready _ _ _ _ _ _ _ _ _ P M R G X Y Call)
      as (W & S & D & Q & A & Empty).
    destruct (empty_execution 44 _ W S Q A Empty) as (b & z & Tr & _).
    rewrite (follow_empty _ _ _ Tr) in Copy. destruct (ofl z).
    + injection Copy as <- <-.
      destruct (trace_initial _ _ _ _ _ _ _ _ _ P X Call) as [_ [_ [SP _]]].
      exact (conj eq_refl (eq_trans (proj1 (proj2 (empty_registers _ _ _ _ Tr))) SP)).
    + destruct (run_stores result_code 388 z) as [[bytes nextpc]|];discriminate.
  - assert (Nonempty : t <> Leaf) by (intros ->;exact (Y Root)).
    destruct (prefix_reaches_loop _ _ _ _ _ _ _ _ _ P M R G X Root T Clear Nonempty)
      as (b & Start & (Linked & _ & Pointer & Layout) & _ & _ & SP & _).
    rewrite (replay_right_loop _ _ _ _ _ _ Start) in Run.
    apply resume_table_exact in Run as [exit [Loop Finish]].
    destruct last as [| |pc u|[pc u|]];try exact I.
    + apply finish_row_error in Finish. subst exit.
      destruct (cursor_entry _ _ _ _ _ Linked Nonempty Pointer Bound) as (v & Seek & At & _ & Keep & _).
      unfold table_loop in Loop. rewrite Seek in Loop.
      destruct (row_fault_stack _ _ _ _ _ Frame (route_start place _ _ Bound)
        _ _ _ _ _ _ _ Linked At Loop) as [Pc Saved].
      exact (conj Pc (eq_trans Saved (eq_trans Keep SP))).
    + apply finish_constant in Finish as (n & v & -> & End).
      destruct (loop_done _ _ _ _ _ _ _ _ _ _ Frame Linked Layout Nonempty Pointer Bound Loop)
        as (_ & _ & Final & _).
      destruct (loop_done_stack _ _ _ _ _ _ _ _ _ _ Frame Linked Layout Nonempty Pointer Bound Loop)
        as (_ & Saved & _).
      destruct (last_exit_exact _ _ _ Final End) as (Pc & _ & [_ [Keep _]] & _).
      exact (conj Pc (eq_trans Keep (eq_trans Saved SP))).
Qed.

Definition fault_request E s site pc u :=
  pc = handler_pc site /\ regs u 4 = s /\
  exists f, request_at pc u = Some f /\ valid_request site u s f /\
    text_image site (file f 7) /\
    forall n,
      (demand_of E n (Text (String.length (detail site))) =
        Ask (NativeCxxPlatform.Request (file f 7) 1) <-> matching_text E n site) /\
      (matching_text E n site -> forall sc env M, below n M ->
        exists m, (n < m)%nat /\ ends (diagnostic E sc env site) (State M n)
          (diagnostic_result M m site
            (if refuses E n 0 (NativeCxxPlatform.Request (file f 7) 1)
             then Some AllocationFailure else None))).

Lemma fault_to_request : forall E s site pc u, room_for_frames s ->
  pc = handler_pc site /\ regs u 4 = s -> fault_request E s site pc u.
Proof.
  intros * Room [-> Stack]. split;[reflexivity|]. split;[exact Stack|].
  destruct (diagnostic_request site u s Room Stack) as (f & Run & Valid).
  exists f. split;[exact Run|]. split;[exact Valid|].
  split;[rewrite (proj1 Valid);apply text_image_exact|].
  intro n. rewrite (proj1 Valid). split;[exact (text_demand_exact _ _ _)|].
  intros Match sc env M Fresh.
  destruct (diagnostic_exact E sc env site M n Fresh) as (m & Later & End & _).
  rewrite (diagnostic_service _ _ _ Match) in End.
  exists m. exact (conj Later End).
Qed.

Definition diagnostic_path E s last :=
  match last with
  | CoefficientStop pc u => fault_request E s Coefficient pc u
  | ConstantStop (TakenOverflow pc u) => fault_request E s Constant pc u
  | _ => True
  end.

Theorem machine_diagnostic : forall E s p q dst tls r t place n pc x y offer visits last,
  input_rep s p q dst tls n r place t pc x y ->
  machine_at s p q dst tls r offer t place n = Some (visits,last) ->
  diagnostic_path E s last.
Proof.
  intros * (Entry & _ & _ & [Empty _] & _) Run.
  pose proof (placement_stack _ _ _ _ (proj1 Entry)) as Room.
  unfold machine_at,guarded_subtraction in Run.
  pose proof (subtraction_stack _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry
    (checked_services_framed place t offer) Empty (le_n _) Run) as Stack.
  destruct last as [| |ip u|[ip u|]];try exact I;
    exact (fault_to_request E s _ ip u Room Stack).
Qed.
