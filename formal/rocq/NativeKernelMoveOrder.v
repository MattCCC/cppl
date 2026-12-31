(* Calls with one potentially effectful expression that may also move
   from objects. A normal interpreter return, including a refusal by
   the callee, is reproduced in every order of argument evaluation. *)
From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxReadOrder
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxEquations NativeCxxSimpleCalls NativeKernelProgram
  NativeKernelEntryOrder NativeKernelCallSites NativeCxxSingleAction NativeCxxSparseOrder
  NativeKernelSparseCalls Syntax NativeKernelObjects NativeKernelEncoding NativeKernelLogic
  NativeKernelFloatFactTerms NativeKernelIntFactTerms NativeKernelVariableOrder NativeKernelFactOrder NativeCxxSparseFailure
  NativeKernelFieldOrder NativeCxxMoveNames NativeCxxMoveOrder NativeCxxOrderBridge.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition move_site (p : site) :=
  Nat.leb (length (filter (fun e => negb (direct_field e)) (snd p))) 1.
Definition move_calls f := filter move_site (complex_calls f).
Definition compound_calls f := filter (fun p => negb (move_site p)) (complex_calls f).

Lemma split_move_calls : forall f, Permutation (complex_calls f) (move_calls f ++ compound_calls f).
Proof.
  intros f. unfold move_calls, compound_calls. generalize (complex_calls f).
  intros sites. induction sites as [|p sites IH]; [constructor|].
  cbn [filter]. destruct (move_site p); [now apply perm_skip|].
  eapply Permutation_trans; [apply perm_skip; exact IH|apply Permutation_middle].
Qed.

Lemma field_operands : forall platform call f env es,
  length (filter (fun e => negb (direct_field e)) es) = 0 ->
  Forall constant_operand (entry_roles platform call f env es).
Proof.
  intros platform call f env es. unfold entry_roles, call_roles.
  induction es as [|e es IH]; [constructor|].
  cbn [filter roles_in]. destruct (direct_field e) eqn:B; cbn [negb length]; [|discriminate].
  intros H. destruct (drops_self env e); [now apply IH|].
  constructor; [now apply direct_operand|now apply IH].
Qed.

Lemma isolated_move : forall platform call f env es,
  length (filter (fun e => negb (direct_field e)) es) <= 1 ->
  isolated (entry_roles platform call f env es).
Proof.
  intros platform call f env es. unfold entry_roles, call_roles.
  induction es as [|e es IH]; [intros; exact I|].
  cbn [filter roles_in]. intros Len.
  destruct (direct_field e) eqn:B; cbn [negb length] in Len.
  - destruct (drops_self env e); [now apply IH|]. left. split; [now apply direct_operand|now apply IH].
  - destruct (drops_self env e); [apply IH; lia|]. right.
    exact (field_operands platform call f env es ltac:(lia)).
Qed.

Theorem moved_call_returns : forall f i es,
  In (i, es) (move_calls f) ->
  forall platform call env d s t v,
  call_with_modes kernel_names kernel_global kernel_layout platform kernel_tables call (scope_of f) env None i es d s = Some (Returned t v) ->
  let us := entry_roles platform call f env es in
  forall order, Permutation order us ->
    (exists run, arranged rv us order run) /\
    forall run, arranged rv us order run ->
      run (call i) d (if free false us then begun us s else s) = Some (Returned t v).
Proof.
  intros f i es Member platform call env d s t v Model us order Perm.
  split; [now apply every_order|].
  apply filter_In in Member as [_ Test]. unfold move_site in Test. apply Nat.leb_le in Test.
  unfold call_with_modes in Model. cbn [argument_units] in Model. intros run Plan.
  exact (isolated_returns _ _ _ (passive_arguments _ _ _ _ _ _ _ _ _)
    (isolated_move platform call f env es Test) _ _ _ _ _ Model _ _ Plan).
Qed.

Example move_inventory :
  (length (flat_map (fun fn => move_calls (snd fn)) kernel_functions),
   length (flat_map (fun fn => compound_calls (snd fn)) kernel_functions)) = (38, 261).
Proof. vm_compute. reflexivity. Qed.
