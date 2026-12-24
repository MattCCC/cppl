(* Allocation choices can stop a call. They cannot select between
   different normal executions of a captured checker function. *)
From Stdlib Require Import String List ZArith Bool Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue
  NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic
  NativeCxxAllocationAgreement NativeCxxAllocationProgram NativeKernelProgram.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.

Theorem kernel_propagates :
  forallb (fun f => at_heap_level (snd f) || escapes_function kernel_names (snd f)) kernel_functions = true.
Proof. vm_cast_no_check (eq_refl true). Qed.

Lemma checker_propagates : forall i f, kernel_function i = Some f -> escapes_function kernel_names f = true.
Proof.
  intros i f H. unfold kernel_function in H. destruct (table_lookup i kernel_functions) as [g|] eqn:T; [|discriminate].
  destruct (at_heap_level g) eqn:C; [discriminate|]. injection H as ->.
  assert (In (i, f) kernel_functions) as M.
  { revert T. generalize kernel_functions. intros l. induction l as [|[j g] l IH]; cbn [table_lookup]; intros T; [discriminate|].
    destruct (Pos.eqb_spec i j) as [->|]; [injection T as ->; left; reflexivity | right; exact (IH T)]. }
  pose proof (proj1 (forallb_forall _ _) kernel_propagates _ M) as K. cbn [snd] in K. rewrite C in K. exact K.
Qed.

Lemma body_agreement : forall E F d call call',
  (forall n, turn F n = turn E n) ->
  (forall i args, agrees d (call i args) (call' i args)) ->
  forall i args, agrees d (kernel_body E call i args) (kernel_body F call' i args).
Proof.
  intros E F d call call' Turns Calls i args. unfold kernel_body.
  destruct (kernel_function i) as [f|] eqn:Found; [|apply same_execution].
  apply agree_run_function; [exact Turns | exact Calls | exact (checker_propagates _ _ Found)].
Qed.

Theorem allocator_agreement : forall E F,
  (forall n, turn F n = turn E n) ->
  forall i args d, agrees d (kernel E i args) (kernel F i args).
Proof.
  intros E F Turns i args d.
  assert (Same : forall k i args, agrees d (kernel_at E k i args) (kernel_at F k i args)).
  { induction k as [|k IH]; intros j rs; cbn [kernel_at]; [apply same_execution|].
    apply body_agreement; assumption. }
  intros s. exact (Same d i args s).
Qed.

Theorem allocator_returns : forall E F i args s t t' a b,
  (forall n, turn F n = turn E n) ->
  ends (kernel E i args) s (Returned t a) ->
  ends (kernel F i args) s (Returned t' b) ->
  t = t' /\ a = b.
Proof.
  intros E F i args s t t' a b Turns.
  exact (successful_agreement _ _ _ _ _ _ _ _ (allocator_agreement E F Turns i args)).
Qed.

(* What a handler of a storage failure takes. One of std::bad_alloc takes both
   of its kinds and the std::bad_array_new_length derived from it, one of the
   derived class takes that class alone. *)
Lemma allocation_handler : forall e,
  catches (Some (TyRef (TyConst (TyName "std::bad_alloc" [])))) e =
  match e with AllocationFailure | StorageFailure _ | ArrayLengthFailure _ => true | _ => false end.
Proof. intros []; reflexivity. Qed.
Lemma array_length_handler : forall e,
  catches (Some (TyRef (TyConst (TyName "std::bad_array_new_length" [])))) e =
  match e with ArrayLengthFailure _ => true | _ => false end.
Proof. intros []; reflexivity. Qed.

(* If a failure could be caught and converted to an ordinary value,
   the conclusion would be false even with identical trial selection. *)
Definition recover E := catching (acquire E [Shared] ;; ret true)
  (fun e => if catches (Some (TyRef (TyConst (TyName "std::bad_alloc" [])))) e
            then Some (ret false) else None).

Example recovered_results :
  turn (example_platform true) = turn plain_platform /\
  recover plain_platform 0 (State [] 0) = Some (Returned (State [] 1) true) /\
  recover (example_platform true) 0 (State [] 0) = Some (Returned (State [] 1) false).
Proof. repeat split. Qed.

Example exceptional_handlers :
  escapes_stmt (STry SSkip [(Some (TyName "InvalidBoxAccess" []), SSkip)]) = true /\
  escapes_stmt (STry SSkip [(Some (TyRef (TyConst (TyName "std::bad_alloc" []))), SSkip)]) = false /\
  escapes_stmt (STry SSkip [(Some (TyName "std::length_error" []), SSkip)]) = false /\
  escapes_stmt (STry SSkip [(Some (TyName "std::bad_array_new_length" []), SSkip)]) = false /\
  escapes_stmt (STry SSkip [(Some (TyName "InvalidBoxAccess" []), SSkip); (None, SSkip)]) = false.
Proof. repeat split. Qed.
