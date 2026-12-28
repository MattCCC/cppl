From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxReadOrder
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxEquations NativeCxxSimpleCalls NativeKernelProgram
  NativeKernelEntryOrder KernelEntry NativeKernelCallSites NativeKernelLogic NativeKernelInterface NativeKernelIndexSyntax NativeKernelObjects NativeKernelEncoding
  NativeKernelBinaryParameterOrder NativeKernelSlotExchange NativeKernelIndexClient NativeKernelIndexOrderAgreement NativeKernelIndexOperands
  NativeKernelValues NativeKernelSizes NativeKernelBoxes NativeKernelIndexSiteValues NativeKernelIndexSiteOrder NativeCxxParameterCell
  NativeKernelIndexParameterOrder NativeKernelIndexOrderExact NativeKernelImmediateCall NativeKernelIndexInterleave NativeKernelIndexGroups
  NativeCxxOrderBridge.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Local Abbreviation index_id := ltac:(function_number "kernel/src/substitution.cpp" "checked_index_add" 0) (only parsing).

Lemma no_operand_trials : forall A E us s a b, produces_two us s a b ->
  all_spent us = [] -> trials false us = [] ->
  forall (k : list rv -> exec A) d,
  if interfere us
  then exists order run, arranged A us order run /\ operands E false us k d s = run k d (begun us s)
  else operands E false us k d s = k [a;b] d s.
Proof.
  intros * [x [y [-> [X Y]]]] NoMoves NoTests k d.
  destruct (interfere [x;y]) eqn:Mixed.
  - destruct (operands_arranged A E [x;y] k s NoMoves) as (order & run & Plan & Same).
    exists order, run. split; [exact Plan|exact (Same d)].
  - unfold operands. rewrite Mixed. cbn [in_turn]. unfold chain. rewrite X, Y. reflexivity.
Qed.

Lemma index_no_trials : forall owner f args, In (owner,f) kernel_functions ->
  In (index_id,args) (body_sites f) ->
  forall E call sc env M i n, index_precondition env M args i n ->
  let us := index_operands E call sc env args in
  all_spent us = [] /\ trials false us = [].
Proof.
  intros * Fn Site E call sc env M i n [Offset Binder].
  destruct (index_arguments_exhaustive _ _ _ Fn Site) as [[_ ->]|[[_ ->]|[_ ->]]].
  - destruct (Offset eq_refl) as [p [q [u [_ [[r Amount] _]]]]].
    rewrite (offset_operands _ _ _ _ _ _ Amount). split; reflexivity.
  - destruct (Binder "cutoff" eq_refl) as [_ [p [_ [[r Named] _]]]].
    rewrite (binder_operands _ _ _ _ _ _ _ Named). split; reflexivity.
  - destruct (Binder "depth" eq_refl) as [_ [p [_ [[r Named] _]]]].
    rewrite (binder_operands _ _ _ _ _ _ _ Named). split; reflexivity.
Qed.

Lemma two_unchanged : forall A us s a b, produces_two us s a b ->
  forall order run, arranged A us order run -> forall (k : list rv -> exec A) d,
  run k d s = k [a;b] d s.
Proof.
  intros * [x [y [-> [X Y]]]] order run Plan k d.
  assert (Reads : Forall (inspection d s) [x;y]).
  { constructor; [left; exists a; apply X|constructor; [left; exists b; apply Y|constructor]]. }
  rewrite (inspect_order _ _ _ _ Plan d s Reads k). cbn [in_turn]. unfold chain. rewrite X, Y. reflexivity.
Qed.

Definition index_mode := NativeCxxUnits.ByValue index_type.

Lemma index_modes : forall owner f args, In (owner,f) kernel_functions ->
  In (index_id,args) (body_sites f) ->
  forall env M i n, index_precondition env M args i n ->
  modes_for (param_kinds kernel_tables) index_id (filter (fun e => negb (drops_self env e)) args) =
    Some [index_mode;index_mode].
Proof.
  intros * Fn Site env M i n [Offset Binder].
  destruct (index_arguments_exhaustive _ _ _ Fn Site) as [[_ ->]|[[_ ->]|[_ ->]]].
  - destruct (Offset eq_refl) as [p [q [u [_ [[r Amount] _]]]]].
    cbn [offset_args filter drops_self]. now rewrite Amount.
  - destruct (Binder "cutoff" eq_refl) as [_ [p [_ [[r Named] _]]]].
    cbn [binder_args filter drops_self]. now rewrite Named.
  - destruct (Binder "depth" eq_refl) as [_ [p [_ [[r Named] _]]]].
    cbn [binder_args filter drops_self]. now rewrite Named.
Qed.

Lemma index_unit : forall E u M m a k i, unchanged_operand M u a ->
  gives M a (VInt k (Z.of_nat i)) -> fits_index i ->
  forall d, act (value_unit E kernel_layout u index_mode) d (State M m) =
    Some (Returned (State M m) (RVal (V_index i))).
Proof.
  intros * Act Read Fit d.
  change ((chain (act u) (fun r => chain (into E kernel_layout index_type r)
    (fun v => NativeCxxMachine.ret (RVal v)))) d (State M m) =
      Some (Returned (State M m) (RVal (V_index i)))).
  unfold chain. rewrite (Act d (State M m) (extends_refl M)), (index_conversion E M m a k _ Read d).
  cbv beta iota. rewrite (convert_in_kind (KU 32) (Z.of_nat i));
    [reflexivity|apply in_range; cbn [lowest highest]; unfold fits_index in Fit; numerals; lia].
Qed.

(* These conversions preserve the store. A checked offset already asks
   for an order, and a binder's other argument is a literal. *)
Lemma index_actuals : forall owner f args, In (owner,f) kernel_functions ->
  In (index_id,args) (body_sites f) ->
  forall E call sc env M m i n, index_precondition env M args i n ->
  forall d, index_expr E call sc env (ECall (EFunction index_id) args) d (State M m) =
    call index_id [RVal (V_index i); RVal (V_index n)] d
      (begun (index_operands E call sc env args) (State M m)).
Proof.
  intros * Fn Site E call sc env M m i n Ready d.
  destruct (prepared_at_site E call sc env _ _ _ _ _ _ Fn Site Ready)
    as [x [y [a [b [Shape [A [B [X [[l [L Y]] [I N]]]]]]]]]].
  destruct (index_no_trials _ _ _ Fn Site E call sc env _ _ _ Ready) as [Moves _].
  rewrite index_function, (index_modes _ _ _ Fn Site _ _ _ _ Ready), Shape. rewrite Shape in Moves.
  set (us := [value_unit E kernel_layout x index_mode; value_unit E kernel_layout y index_mode]).
  assert (Clean : all_spent us = []) by exact Moves.
  assert (Clock : interfere us = interfere [x;y]).
  { change (interfere (prepared (value_unit E kernel_layout) [index_mode;index_mode] [x;y]) =
      interfere [x;y]).
    rewrite <- Shape. destruct Ready as [Offset Binder].
    destruct (index_arguments_exhaustive _ _ _ Fn Site) as [[_ ->]|[[_ ->]|[_ ->]]].
    - destruct (Offset eq_refl) as [p [q [u [_ [[r Amount] _]]]]].
      now rewrite (offset_operands _ _ _ _ _ _ Amount).
    - destruct (Binder "cutoff" eq_refl) as [_ [p [_ [[r Named] _]]]].
      now rewrite (binder_operands _ _ _ _ _ _ _ Named).
    - destruct (Binder "depth" eq_refl) as [_ [p [_ [[r Named] _]]]].
      now rewrite (binder_operands _ _ _ _ _ _ _ Named). }
  assert (Same : argument_units E kernel_layout (Some [index_mode;index_mode]) [x;y] (call index_id) =
    operands E false us (call index_id)).
  { change ((if interfere us then
      if free false us then among E false us (spread us (call index_id))
      else fun d s => in_any_order (turn E (next s)) us (spread us (call index_id)) d
        (State (memory s) (S (next s)))
      else in_turn false us (call index_id)) = operands E false us (call index_id)).
    rewrite (proj2 (free_unspent us) Clean). reflexivity. }
  rewrite Same.
  destruct (operands_arranged rv E us (call index_id) (State M m) Clean) as (order & run & Plan & Run).
  rewrite Run. unfold begun. rewrite Clock.
  refine (two_unchanged _ _ _ (RVal (V_index i)) (RVal (V_index n)) _ _ _ Plan _ _).
  destruct (interfere [x;y]); do 2 eexists; split; [reflexivity|split|reflexivity|split];
    first [apply (index_unit _ _ _ _ _ _ _ A X I) | apply (index_unit _ _ _ _ _ _ _ B Y N)].
Qed.

Definition direct_index E sc env args :=
  index_expr E (kernel E) sc env (ECall (EFunction index_id) args).

Theorem index_invoked : forall owner f args, In (owner,f) kernel_functions ->
  In (index_id,args) (body_sites f) ->
  forall E call sc env M m i n, below m M -> index_precondition env M args i n ->
  forall reverse, (forall a b, call index_id [a;b] = ordered_add reverse E a b) ->
  ends (index_expr E call sc env (ECall (EFunction index_id) args))
    (State M m) (index_outcome M (next (begun (index_operands E call sc env args) (State M m))) i n).
Proof.
  intros * Fn Site E call sc env M m i n Below Ready reverse Entry.
  pose proof (prepared_at_site E call sc env _ _ _ _ _ _ Fn Site Ready) as Prepared.
  destruct Prepared as (x & y & a & b & _ & _ & _ & _ & _ & I & N).
  set (s' := begun (index_operands E call sc env args) (State M m)).
  assert (Start : s' = State M (next s') /\ m <= next s').
  { unfold s', begun. destruct (interfere _); cbn [memory next]; split; [reflexivity|lia|reflexivity|lia]. }
  destruct Start as [Eta Later].
  assert (Values : index_arguments M (RVal (V_index i)) (RVal (V_index n)) i n).
  { split; [reflexivity|]. split; [exists (KU 32); now split; [left|]|now split]. }
  destruct (index_stabilizes reverse E M (next s') _ _ i n (below_later _ _ _ Below Later) Values) as [k Step].
  exists k. intros d Depth. rewrite (index_actuals _ _ _ Fn Site _ _ _ _ _ _ _ _ Ready), Entry.
  fold s'. rewrite Eta. now apply Step.
Qed.

Theorem index_source : forall owner f args, In (owner,f) kernel_functions ->
  In (index_id,args) (body_sites f) ->
  forall E sc env M m i n, below m M -> index_precondition env M args i n ->
  ends (direct_index E sc env args) (State M m)
    (index_outcome M (next (begun (index_operands E (kernel E) sc env args) (State M m))) i n).
Proof.
  intros * Fn Site E sc env M m i n Below Ready.
  eapply (index_invoked _ _ _ Fn Site E (kernel E) _ _ _ _ _ _ Below Ready false).
  intros. reflexivity.
Qed.
