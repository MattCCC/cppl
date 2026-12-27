(* Comparison calls originate in map operations. The receiver is a
   fresh value and neither formal requires write authority on a key. *)
From Stdlib Require Import List Bool Arith ZArith Relations String.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeKernelProgram NativeKernelSourceDispatch NativeUnrTarget NativeUnrMachine NativeUnrHost
  NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrScope
  NativeUnrBufferJoin NativeUnrBufferStack NativeUnrBufferEndpoint
  NativeUnrBufferSteps NativeUnrBufferDefinitions NativeUnrBufferActive
  NativeUnrBufferGuarded NativeUnrBufferUnwind NativeUnrBufferVisible
  NativeUnrBufferOrigins NativeUnrBufferWorld NativeUnrBufferDirect
  NativeUnrBufferLinks NativeUnrBufferPermissions NativeUnrBufferDistance NativeUnrBufferAccessSteps NativeUnrBufferAccessControl
  NativeUnrBufferAccessPrograms NativeUnrBufferAccessGrant
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxTyping NativeKernelEncoding NativeUnrBufferReview NativeUnrBufferProtection NativeUnrMarks NativeUnrBufferInput NativeUnrBufferCalls
  NativeUnrBufferAgreement NativeUnrBufferClosures NativeUnrBufferStructural NativeUnrBufferWholeStore
  NativeUnrBufferDecl NativeUnrBufferAccessMembers NativeUnrBufferAccessHandles
  NativeUnrBufferPrograms NativeUnrBufferBindings NativeUnrBufferStatements NativeUnrBufferAccessBinding
  NativeUnrBufferAccessPlans NativeUnrBufferAccessNames NativeUnrBufferAccessOperands
  NativeUnrBufferControl NativeUnrBufferAccessFlow NativeUnrBufferAccessCleanup
  NativeUnrBufferExpressions NativeUnrBufferAccessLibrary NativeUnrBufferAccessBuiltins NativeUnrBufferAccessFields NativeUnrBufferAccessConstructors NativeUnrBufferAccessGuard NativeCxxOrder
  NativeUnrBufferAccessIndirect NativeUnrBufferAccessSelfReturn NativeUnrBufferAccessRoute
  NativeUnrBufferAccessLocals NativeUnrBufferAccessVisit NativeUnrBufferAccessDispatch
  NativeUnrBufferAccessDefaults NativeUnrBufferAccessEntry NativeUnrBufferAccessFieldCalls
  NativeUnrBufferAccessApplications NativeUnrBufferAccessTest NativeUnrBufferAccessSyntax NativeUnrBufferAccessTargets
  NativeUnrBufferAccessContext NativeUnrBufferAccessLaunch NativeUnrBufferAccessLambda NativeUnrBufferAccessRoles NativeUnrBufferAccessSpecial NativeUnrBufferAccessMaps NativeUnrBufferAccessNamed NativeUnrBufferAccessVectorEntry NativeUnrBufferAccessInvocations NativeUnrBufferAccessConstruction
  NativeUnrBufferAccessStar NativeUnrBufferAccessSubscript NativeUnrBufferAccessProjection NativeUnrBufferAccessCaptured NativeUnrBufferAccessIdentifiers NativeCxxInduction NativeUnrBufferAccessRange.
From CppL Require NativeUnrOrder NativeUnrLibrary NativeUnrSource NativeUnrRun NativeCxxLogic NativeUnrBufferWholeUses NativeUnrMarksSurvey NativeUnrBufferAccessArithmetic
  NativeUnrBufferUpdateDeclaration NativeUnrBufferOperandOrigin NativeUnrCalls NativeUnrArgumentPositions NativeUnrBufferFuel NativeUnrRunWithin NativeUnrBufferSwap NativeCxxCallPoints.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation enter := (NativeUnrHost.entered captured).
Local Abbreviation open := (NativeUnrHost.opened captured).
Module L := NativeUnrLibrary.
Module Text := NativeUnrSource.
Local Abbreviation marks := NativeUnrRun.kernel_marks.
Module W := NativeUnrBufferWholeUses.
Module A := NativeUnrBufferAccessArithmetic.
Module Survey := NativeUnrMarksSurvey.
Module Args := NativeUnrArgumentPositions.
Module D := NativeUnrBufferUpdateDeclaration.
#[local] Instance policy : reference_policy := SeparateMembers.

Module Trace := NativeUnrBufferOperandOrigin.

Definition comparison_shape j :=
  match kernel_function j with
  | None => false
  | Some f => negb (no_receiver f) && negb (initializing f) &&
      forallb (fun p => negb (write_param j f (par_name p) &&
        is_reference (par_type p))) (fn_params f)
  end.

Lemma comparison_form : forall c j, for_class c (functors kernel_tables) = Some j ->
  j <> 320%positive /\ j <> 321%positive /\ comparison_shape j = true.
Proof.
  intros * Site. destruct (comparator_sites _ _ Site) as [Pair|Pair];
    injection Pair as -> ->.
  all: split; [discriminate|split; [discriminate|vm_compute; reflexivity]].
Qed.

Section Comparisons.

Variable z : O.ghost * drawing.
Variable path : Trace.path_edge.
#[local] Instance this_prefix : prefix_kind := FirstOn (Via path) z.
Variable i : invocation.
Variable a n : nat.
Local Abbreviation safe := (protects i a n).
Local Abbreviation results := (permitted_value i a).
Local Abbreviation gives := (permitted_result i a).
Local Abbreviation writes := (write_place i a).
Local Abbreviation runs := (delivers i a n).
Local Abbreviation caught := (NativeUnrBufferDistance.catches i a n).
Local Abbreviation held := (handle i z).
Local Abbreviation checked := (bound_result i a n).
Local Abbreviation regular := (@respects stack_only unobserved _).
Local Abbreviation named := (parameters z i a).
Local Abbreviation mutable := (A.write_target i a).
Local Abbreviation evaluate := (Text.eval kernel_names kernel_global kernel_layout kernel_tables marks).
Local Abbreviation execute := (Text.exec_stmt kernel_names kernel_global kernel_layout kernel_tables marks).
Local Abbreviation reads := (NativeUnrBufferPermissions.read_place i a).
Local Abbreviation returns := (call_result i a).
Local Abbreviation initial := (Text.init_value kernel_names kernel_global kernel_layout kernel_tables marks).
Local Abbreviation known := (locals z i a).
Local Abbreviation target := (method_object i a true).
Local Abbreviation state_ok := (matches z path i a).
Local Abbreviation comparative := (comparisons i a n).

Lemma key_value : forall r, key_right i a r -> gives r.
Proof. intros [] Good; first [exact Good|contradiction]. Qed.

Theorem compared_bodies : shorter_bodies z path i a n -> comparative.
Proof.
  intros Resume c j x y Site X Y.
  destruct (comparison_form _ _ Site) as (Other & Source & Shape).
  unfold comparison_shape in Shape.
  destruct (kernel_function j) as [f|] eqn:Found; [|discriminate].
  apply andb_prop in Shape as [Form Params]. apply andb_prop in Form as [Member Ordinary].
  apply negb_true_iff in Member, Ordinary.
  assert (Both : Forall gives [x;y]) by
    (constructor; [exact (key_value x X)|constructor; [exact (key_value y Y)|constructor]]).
  assert (ArgsOK : requested i a (write_param j f) f [x;y]).
  { intros d p r Param At. split.
    - exact (proj1 (Forall_forall _ _) Both r (nth_error_In _ _ At)).
    - intros Write Ref.
      pose proof (proj1 (forallb_forall _ _) Params p (nth_error_In _ _ Param)) as Test.
      apply negb_true_iff in Test. apply andb_false_iff in Test as [False|False]; congruence. }
  eapply widen_result with (P:=function_result i a f).
  - apply (shorter_entry z i a n _ _ _ _ Found). intros m Less.
    refine (receiver_entry z i a m j f _ _ (write_param j f) (changes_self j)
      Found Other Source Member Ordinary _ _ Both ArgsOK _).
    + intros v [<-|H]; [constructor|contradiction].
    + intros _ p Eq. discriminate Eq.
    + intros p Read Right. exact (method_names z path i a m j f p Found Member Right
        (ordinary_invocation z path i a m j f (other_calls z path i a n Resume j (receiver_number _ _ Found Member) m Less f Found) Source)).
  - intros r H. unfold function_result in H. destruct (declared_kind f);
      [eapply kind_permitted; exact H|exact H].
Qed.
End Comparisons.
