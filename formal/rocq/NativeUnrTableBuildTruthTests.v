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

From CppL Require Import NativeUnrTableBuildProposition NativeUnrTableBuildEqualityInputs
  NativeUnrTableBuildValue NativeUnrTableBuildLinks NativeUnrTableBuildOperand NativeUnrTableBuildRunFinish
  NativeUnrTableBuildEmpty NativeUnrTableBuildText NativeUnrTableSubtractText NativeUnrTableValueLookup
  NativeUnrTableRegistrationNext NativeUnrTablePathRanges NativeUnrTablePathCoverage NativeUnrTablePathRepeat
  NativeUnrTableBuildPrefixFlow NativeUnrTableRegistrationInput.
From CppL Require NativeUnrTableStack NativeKernelLinearMembers Syntax.
Local Abbreviation charged := NativeUnrTableStack.charged.
From CppL Require Import NativeUnrTableBuildFactOperands NativeUnrTableBuildFactReturn
  NativeUnrTableBuildEntry NativeUnrTableBuildRemainder NativeUnrTablePathConvertText NativeUnrTableRegistrationBound.
From CppL Require Import NativeUnrTableBuildNormalPair NativeUnrTableBuildFactCompare
  NativeUnrTableBuildBoundsReturn NativeUnrTablePathGuard.
From CppL Require NativeKernelLiteral NativeUnrBufferStack.

Local Abbreviation box f := (expression_pointer f).

From CppL Require Import NativeUnrTableBuildNormalCompare.

Definition literal_location d :=
  extend 0 (NativeCxxValue.member (box d) F_node) (PAlt 1).
Definition truth_value (refute : bool) z :=
  if refute then Z.eqb z 0 else negb (Z.eqb z 0).
Definition ask_truth a condition h :=
  Invoke 439 [RLoc (at_cell a);RLoc condition;RVal (VBool h)].
Definition truth_stack K n f d j :=
  Automatic j :: Automatic d :: Automatic f :: equality_frame n K.
Definition truth_store M f lhs d rhs j source :=
  eq_memory (normalized_pair M f lhs d rhs) j (literal_location source).
Definition truth_return (ret : rv -> command) :=
  forall ok v, let result := RVal (VExp RUnit (RClass C_CoreError) ok v) in
  ret result = Leave (Leave (Leave (Leave (Leave (Return result))))).

Local Ltac call_truth E X Node Y Number Builder Wide z other :=
    do 2 (eapply pass_load;[exact (NativeCxxHeapLogic.fetch_cell _ _ _ _ X)|reflexivity|reflexivity|expose_source]);
    eapply pass_part;[exact X|reflexivity|expose_source];
    eapply pass_load;[exact Node|reflexivity|reflexivity|expose_source];
    eapply pass_part;[exact X|reflexivity|expose_source];
    apply pass_begin;expose_source;
    eapply pass_load;[exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source];
    apply pass_order;let digit := fresh "digit" in intro digit;cbv beta;
    lazymatch goal with |- context[truth_value ?neg ?val] =>
      bounds_arguments E digit [RLoc (box other);RVal (VBool (truth_value neg val))] end;
    [apply Forall2_cons;[intro;bounds_deref Y|apply Forall2_cons;[intro|apply Forall2_nil]];
      do 2 (expose_source;eapply pass_load;[exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|]);
      expose_source;eapply pass_load;[exact Number|reflexivity|reflexivity|expose_source];
      change (Z.max 128 32) with 128%Z;
      rewrite (NativeCxxInteger.convert_in_kind _ _ (proj2 (NativeKernelLinear.wide_in_kind z) Wide)),
        (NativeCxxInteger.convert_in_kind (KI 128) 0 eq_refl);
      unfold truth_value;destruct (Z.eqb z 0);apply resting
    |expose_source;eapply pass_peek;[exact Builder|reflexivity|apply resting]].

Lemma right_literal : forall E refute a p n f d lhs w s z M K fields,
  let rhs := Syntax.Lit w s z in let N := normal_slot f lhs M in
  let L := truth_store M f lhs d rhs (S d) d in
  a < f -> f < d -> fits_wide z -> fetch M (at_cell a) = Some (VObj C_Builder fields) ->
  exists ret, truth_return ret /\
  passage E [] (Running (boolean_rhs refute a p n f (RVal (normalized rhs))) (Automatic f :: equality_frame n K)
      (State N d))
    (Running (ask_truth a (box f) (truth_value refute z) ret)
      (truth_stack K n f d (S d)) (State L (S (S (S d))))).
Proof.
  intros * Early Before Wide Obj.
  set (B := normalized_pair M f lhs d rhs).
  assert (X : lookup d B = Some (Cell 0 (normalized rhs))) by apply NativeCxxHeapLogic.lookup_cons_eq.
  assert (Node : fetch B (NativeCxxValue.member (box d) F_node) =
    Some (VAlt 1 (VObj C_Literal [(F_type,type_value w s);(F_value,V_wide z)]))).
  { unfold fetch. change (root _) with d. rewrite X. reflexivity. }
  assert (Builder : fetch L (at_cell a) = Some (VObj C_Builder fields)).
  { unfold L,truth_store,eq_memory,normalized_pair,normal_slot. rewrite !NativeCxxLogic.fetch_there by (cbn;lia). exact Obj. }
  assert (Y : lookup f L = Some (Cell 0 (normalized lhs))).
  { unfold L,truth_store,eq_memory,normalized_pair,normal_slot.
    do 2 rewrite NativeCxxHeapLogic.lookup_cons_ne by lia. apply NativeCxxHeapLogic.lookup_cons_eq. }
  assert (Number : fetch L (NativeCxxValue.member (literal_location d) F_value) = Some (V_wide z)).
  { unfold L,truth_store,eq_memory. rewrite NativeCxxLogic.fetch_there by (change (d <> S d);lia).
    fold B. unfold fetch. change (root _) with d. rewrite X. reflexivity. }
  destruct refute; eexists; split.
  2,4: expose_source;apply pass_begin;expose_source;
    eapply pass_load;[exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source];
    call_truth E X Node Y Number Builder Wide z f.
  all: intros [] v;reflexivity.
Qed.

Lemma left_literal : forall E refute a p n f d rhs w s z M K fields,
  let lhs := Syntax.Lit w s z in let N := normal_slot f lhs M in
  let L := truth_store M f lhs d rhs (S (S d)) f in
  a < f -> f < d -> fits_wide z -> fetch M (at_cell a) = Some (VObj C_Builder fields) ->
  not_literal rhs ->
  exists ret, truth_return ret /\
  passage E [] (Running (boolean_rhs refute a p n f (RVal (normalized rhs))) (Automatic f :: equality_frame n K)
      (State N d))
    (Running (ask_truth a (box d) (truth_value refute z) ret)
      (truth_stack K n f d (S (S d))) (State L (S (S (S (S d)))))).
Proof.
  intros * Early Before Wide Obj (j & right & R & NotR).
  set (B := normalized_pair M f lhs d rhs).
  assert (Top : lookup d B = Some (Cell 0 (normalized rhs))) by apply NativeCxxHeapLogic.lookup_cons_eq.
  assert (Check : fetch B (NativeCxxValue.member (box d) F_node) = Some (VAlt j right)).
  { unfold fetch. change (root _) with d. rewrite Top. unfold normalized. rewrite R. reflexivity. }
  assert (X : lookup f B = Some (Cell 0 (normalized lhs))).
  { unfold B,normalized_pair,normal_slot. rewrite NativeCxxHeapLogic.lookup_cons_ne by lia.
    apply NativeCxxHeapLogic.lookup_cons_eq. }
  assert (Node : fetch B (NativeCxxValue.member (box f) F_node) =
    Some (VAlt 1 (VObj C_Literal [(F_type,type_value w s);(F_value,V_wide z)]))).
  { unfold fetch. change (root _) with f. rewrite X. reflexivity. }
  assert (Builder : fetch L (at_cell a) = Some (VObj C_Builder fields)).
  { unfold L,truth_store,eq_memory,normalized_pair,normal_slot. rewrite !NativeCxxLogic.fetch_there by (cbn;lia). exact Obj. }
  assert (Y : lookup d L = Some (Cell 0 (normalized rhs))).
  { unfold L,truth_store,eq_memory. rewrite NativeCxxHeapLogic.lookup_cons_ne by lia. exact Top. }
  assert (Number : fetch L (NativeCxxValue.member (literal_location f) F_value) = Some (V_wide z)).
  { unfold L,truth_store,eq_memory. rewrite NativeCxxLogic.fetch_there by (change (f <> S (S d));lia).
    fold B. unfold fetch. change (root _) with f. rewrite X. reflexivity. }
  assert (Plain : NativeUnrMarks.iterator_here NativeUnrRun.kernel_marks division_scope
       (EId "lhs" []) = false) by (vm_compute; reflexivity).
  destruct refute; eexists; split.
  2,4: expose_source;apply pass_begin;expose_source;
    eapply pass_load;[exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source];
    do 2 (eapply pass_load;[exact (NativeCxxHeapLogic.fetch_cell _ _ _ _ Top)|reflexivity|reflexivity|expose_source]);
    eapply pass_part;[exact Top|reflexivity|expose_source];
    eapply pass_load;[exact Check|reflexivity|reflexivity|expose_source];
    rewrite NotR;expose_source;apply pass_begin;expose_source;
    eapply pass_load;[exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source];
    apply pass_leave;expose_source;rewrite Plain;expose_source;
    call_truth E X Node Y Number Builder Wide z d.
  all: intros [] v;reflexivity.
Qed.
