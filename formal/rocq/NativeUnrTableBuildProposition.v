From Stdlib Require Import List String Bool ZArith Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxSemantics
  NativeCxxValue NativeCxxPlatform NativeCxxMachine NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelInterface NativeKernelLinearState NativeKernelOrderedTable
  NativeUnrTarget NativeUnrMachine NativeUnrLibrary NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform
  NativeUnrKernelMembers NativeUnrPlatforms NativeUnrBufferMachine NativeUnrTableLogic NativeUnrTableSearch
  NativeUnrTablePicks NativeUnrTablePickedHost NativeUnrTableRangeSteps NativeUnrTableBuilder NativeUnrTableBirth
  NativeUnrTableArguments NativeUnrTableClientPath NativeUnrTableRegistrationConstrain
  NativeUnrTablePathStep NativeUnrTableBuildPrefix.
From CppL Require NativeUnrSource NativeUnrRun NativeUnrMarks NativeUnrBufferEndpoint NativeUnrBufferHost
  NativeCxxLogic NativeCxxHeapLogic NativeKernelLinear NativeKernelTrees Linear.
Import BodySteps ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Opaque NativeUnrMarks.iterator_here NativeUnrMarks.table_here NativeUnrMarks.declared_class
  NativeUnrMarks.table_entry NativeUnrMarks.given_here.

From CppL Require Import NativeUnrTableRegistrationBound NativeUnrTableRegistrationInput
  NativeUnrTablePathConvertText.
From CppL Require Syntax.
Local Opaque NativeCxxInteger.convert.

Definition proposition_call (refute : bool) a p :=
  Invoke (if refute then 436 else 435) [RLoc (at_cell a);RLoc p].
Definition equality_part p cl := extend (generation cl) (NativeCxxValue.member p F_node) (PAlt 0).
Definition eq_memory M (n : nat) q := (n,Cell 0 (VPtr (Some q))) :: M.
Definition eq_value w s x y :=
  VObj C_Eq [(F_type,enc_ty (Syntax.TInt w s));(F_lhs,enc_of_term x);(F_rhs,enc_of_term y)].

Definition fact_code := Eval vm_compute in match kernel_function 435 with
  | Some f => match fn_body f with Some (SBlock b) => b | _ => SSkip end
  | _ => SSkip end.
Definition refute_code := Eval vm_compute in match kernel_function 436 with
  | Some f => match fn_body f with Some (SBlock b) => b | _ => SSkip end
  | _ => SSkip end.

Definition integer_tail := Eval vm_compute in match fact_code with
  | SSeq _ (SSeq _ (SSeq _ t)) => t | _ => SSkip end.
Definition refute_tail := Eval vm_compute in match refute_code with
  | SSeq _ (SSeq _ (SSeq _ (SSeq _ t))) => t | _ => SSkip end.
Definition equality_env (refute : bool) a p n :=
  [("type",LObj (RClass C_IntType) (at_cell (S n)));
   ("equality",LObj RPtr (at_cell n));
   (if refute then "goal" else "proposition",LRef (RClass C_Proposition) p);
   ("this",LRef RAny (at_cell a))].
Definition equality_exit c :=
  Leave (Leave (then_ (done c) (done CNext) (fun u => NativeUnrSource.returned division_kind u Return))).
Definition typed_equality refute a p n :=
  run_statement division_kind None (equality_env refute a p n)
    (if refute then refute_tail else integer_tail)
    (fun _ => done CNext) equality_exit.

Lemma equality_enter : forall E refute a p k K M n w s x y cl,
  let q := equality_part p cl in
  let L := eq_memory M n q in
  root p < n -> lookup (root p) M = Some cl -> current p cl = true ->
  fetch M p = Some (enc_of_prop (Syntax.PEq (Syntax.TInt w s) x y)) ->
  passage E [] (Running (proposition_call refute a p k) K (State M n))
    (Running (typed_equality refute a p n)
      (Automatic (S n) :: Automatic n :: Caller k :: K)
      (born (type_value w s) (State L (S n)))).
Proof.
  intros * Earlier At Live Arg.
  assert (Node : fetch M (NativeCxxValue.member p F_node) = Some (VAlt 0 (eq_value w s x y)))
    by (eapply NativeCxxLogic.fetch_member; [exact Arg|reflexivity]).
  assert (EqObj : fetch M q = Some (eq_value w s x y))
    by (eapply NativeCxxLogic.fetch_extend;[exact At|exact Node|reflexivity]).
  set (ty := NativeCxxValue.member q F_type).
  set (node := NativeCxxValue.member ty F_node).
  assert (Ty : fetch L ty = Some (enc_ty (Syntax.TInt w s))).
  { unfold L,eq_memory. rewrite NativeCxxLogic.fetch_there by (change (root p <> n);lia).
    eapply NativeCxxLogic.fetch_member; [exact EqObj|reflexivity]. }
  assert (Nt : fetch L node = Some (VAlt 0 (type_value w s))).
  { eapply NativeCxxLogic.fetch_member; [exact Ty|reflexivity]. }
  assert (Slot : lookup (root node) L = Some cl).
  { unfold L,eq_memory. rewrite NativeCxxHeapLogic.lookup_cons_ne by (change (root p <> n);lia). exact At. }
  assert (Current : current node cl = true).
  { unfold fetch in Nt. rewrite Slot in Nt. destruct (current node cl);[reflexivity|discriminate Nt]. }
  assert (Int : fetch L (extend (generation cl) node (PAlt 0)) = Some (type_value w s)).
  { eapply NativeCxxLogic.fetch_extend;[exact Slot|exact Nt|reflexivity]. }
  assert (Test : forall F f, passage E []
    (Running (Invoke test_integer [RLoc ty] f) F (State L (S n)))
    (Running (f (RVal (VBool true))) F (State L (S n)))).
  { intros. unfold test_integer. nested_call. expose_source. step_control. expose_source.
    eapply pass_load;[exact Nt|reflexivity|reflexivity|expose_source].
    step_control. expose_source. step_control. apply resting. }
  assert (Read : forall F f, passage E []
    (Running (Invoke read_integer [RLoc ty] f) F (State L (S n)))
    (Running (f (RLoc (extend (generation cl) node (PAlt 0)))) F (State L (S n)))).
  { intros. unfold read_integer. nested_call. expose_source.
    eapply pass_load;[exact Nt|reflexivity|reflexivity|expose_source].
    eapply pass_part;[exact Slot|exact Current|expose_source].
    step_control. apply resting. }
  destruct refute; unfold proposition_call.
  all: nested_call;expose_source;eapply pass_peek;[exact Arg|reflexivity|expose_source].
  1: eapply pass_load;[exact Node|reflexivity|reflexivity|expose_source].
  all: eapply pass_load;[exact Node|reflexivity|reflexivity|expose_source].
  all: eapply pass_part;[exact At|exact Live|expose_source].
  all: apply pass_begin;expose_source.
  all: do 3 (eapply pass_load;[exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source]).
  all: eapply pass_peek;[exact Ty|reflexivity|expose_source].
  all: eapply (passage_join E [] _ _ [] _ (Test _ _));expose_source.
  all: do 2 (eapply pass_load;[exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source]).
  all: eapply pass_peek;[exact Ty|reflexivity|expose_source].
  all: eapply (passage_join E [] _ _ [] _ (Read _ _));expose_source.
  all: eapply pass_load;[exact Int|reflexivity|reflexivity|expose_source];apply pass_begin;apply resting.
Qed.
