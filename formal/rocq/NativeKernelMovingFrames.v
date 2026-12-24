From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import IntFacts FloatFacts NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxHeapLogic NativeCxxPermutations NativeCxxArgumentOrder NativeCxxReadOrder
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxEquations NativeCxxSimpleCalls NativeKernelProgram
  NativeKernelEntryOrder NativeKernelCallSites NativeCxxSingleAction NativeCxxSparseOrder
  NativeKernelSparseCalls Syntax NativeKernelObjects NativeKernelEncoding NativeKernelLogic
  NativeKernelFloatFactTerms NativeKernelIntFactTerms NativeKernelVariableOrder NativeKernelFactOrder NativeCxxSparseFailure
  NativeKernelFieldOrder NativeCxxMoveNames NativeCxxMoveOrder NativeKernelMoveOrder NativeKernelReturnOrder
  NativeKernelVariableClock NativeCxxTimedArguments NativeKernelVariableTiming NativeKernelCompletedOrder NativeKernelDepth
  NativeCxxFrames NativeKernelBoxes NativeKernelObserverTruth NativeKernelObserverBox NativeKernelObserverPlaces NativeKernelObserverOrder NativeKernelCallCoverage
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
From CppL Require Import NativeKernelFloatFactoryStrategy NativeKernelFactoryRoutes NativeKernelFloatFactoryResults NativeKernelIntegerFactoryParts NativeKernelPremiseHeap NativeKernelPremisePlaces NativeKernelPredicateLiteral.
From CppL Require Import NativeKernelQuantifierPartition NativeKernelQuantifierSites NativeKernelPropositions NativeKernelSubstitution NativeKernelConnectiveConstructors NativeKernelFactoryTypeCalls NativeKernelBoxedField NativeKernelSpendingOrders NativeKernelCleanActions NativeKernelCleanInterleave NativeKernelTwoEvaluations NativeKernelRecursiveExits NativeKernelRowOwners.
From CppL Require Import CheckedSubstitution.
From CppL Require Import NativeKernelExistentialSite.
From CppL Require Import NativeKernelExistentialReads.
From CppL Require Import NativeKernelGoalShift.
From CppL Require Import NativeKernelExistentialOrders NativeKernelMaskedExact NativeKernelLateReplay NativeKernelMemberOrders.
From CppL Require Import NativeKernelExistentialNested.
From CppL Require Import NativeKernelNanPartition NativeKernelExistentialFinish NativeKernelExistentialSchedule.
From CppL Require Import NativeKernelExistentialPartition NativeKernelDynamicParts NativeKernelDynamicSchedule NativeKernelNanPlans NativeKernelNanLocals NativeKernelNanSites NativeKernelNanTests NativeKernelBitSites NativeKernelBitScope NativeKernelIntegerFactoryNames NativeKernelBracedInteger.
From CppL Require Import NativeKernelRowEqualitySites.
From CppL Require Import NativeKernelRowEqualityNames.
From CppL Require Import NativeKernelBracedEquality.
From CppL Require Import Semantics Typing.
From CppL Require Import NativeKernelNegationEquality NativeKernelDivisionEquality.
From CppL Require Import NativeKernelRemainingFive NativeKernelFromTypesSite NativeKernelFromTypesVerified NativeKernelFactoryLists NativeKernelConversionLists NativeKernelFactoryTypeCalls NativeKernelScheduledTruth NativeKernelScheduledExpressions.
From CppL Require Import NativeKernelConversionSupply NativeKernelConversionPlans NativeKernelComparisonSites NativeKernelEqualitySchedules NativeKernelCheckedModes NativeKernelCheckedPosts NativeKernelCheckedExits NativeKernelCheckPlans NativeKernelCheckExits NativeKernelEqualityPartition NativeKernelEqualityExits.
From CppL Require Import NativeKernelMaskedOperand NativeKernelManyMoves NativeKernelManyOrders NativeKernelObservedMoves.
From CppL Require Import NativeKernelStepOperands NativeKernelThreeActions.
From CppL Require Import NativeKernelFloatingClock NativeKernelMovingValues.
From CppL Require Import NativeKernelMovingLists.
From CppL Require Import NativeKernelFloatingSource.
From CppL Require Import NativeKernelFloatingReplay.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition helper_id (two : bool) := if two then floats "f2" 0 else floats "f1" 0.
Definition helper_parameters (two : bool) :=
  [Param (TyName "FloatOp" []) "op";Param (TyName "FloatFormat" []) "f";
   Param (TyName "Term" []) "a"] ++
   if two then [Param (TyName "Term" []) "b"] else [].
(* The text names the type before the call that gives it up with the terms. *)
Definition helper_declaration := SDecl (TyName "Type" []) "type" (IEq float_type_expr).
Definition helper_stmt two :=
  SBlock (SSeq helper_declaration
    (SReturn (Some (ECall (EFunction floating_term_id) (floating_arguments two))))).

Theorem parsed_floating_helpers : forall two,
  match kernel_function (helper_id two) with
  | Some f => Some (fn_params f,fn_body f)
  | None => None end = Some (helper_parameters two,Some (helper_stmt two)).
Proof. intros [];vm_compute;reflexivity. Qed.

Theorem floating_helper_source : forall two, exists f,
  kernel_function (helper_id two) = Some f /\ fn_params f = helper_parameters two /\
    fn_body f = Some (helper_stmt two).
Proof.
  intros two. pose proof (parsed_floating_helpers two) as Parsed.
  destruct (kernel_function (helper_id two)) as [f|];[|discriminate].
  exists f. injection Parsed as A B. exact (conj eq_refl (conj A B)).
Qed.

(* In the scope of each helper the declared type is the kernel's Type. *)
Theorem helper_type : forall two,
  match kernel_function (helper_id two) with
  | Some f => resolved kernel_names (scope_of f) (TyName "Type" [])
  | None => None end = Some (RClass C_Type).
Proof. intros [];vm_compute;reflexivity. Qed.

Definition op_value o := VEnum E_FloatOp (Z.of_nat (fop_number o)).
Definition helper_locals (two : bool) n : environment :=
  (if two then [("b",BObj (RClass C_Term) (at_cell (S (S (S n)))))] else []) ++
  [("a",BObj (RClass C_Term) (at_cell (S (S n))));
   ("f",BObj (REnum E_FloatFormat) (at_cell (S n)));
   ("op",BObj (REnum E_FloatOp) (at_cell n))].
Definition helper_places (two : bool) n :=
  at_cell (S (S n)) :: if two then [at_cell (S (S (S n)))] else [].
Definition helper_values (two : bool) x y := enc_of_term x :: if two then [enc_of_term y] else [].
Definition helper_next (two : bool) n := if two then S (S (S (S n))) else S (S (S n)).
Definition helper_heap M (two : bool) n o F a b : heap :=
  (if two then [(S (S (S n)),Cell 0 b)] else []) ++
   [(S (S n),Cell 0 a);(S n,Cell 0 (V_fmt F));(n,Cell 0 (op_value o))] ++ M.
Definition helper_live M two n o F x y :=
  helper_heap M two n o F (enc_of_term x) (enc_of_term y).
Definition helper_spent M two n o F := helper_heap M two n o F VMoved VMoved.

Lemma helper_fresh : forall M two n o F a b, below n M ->
  below (helper_next two n) (helper_heap M two n o F a b).
Proof.
  intros M [] n o F a b B;cbn [helper_next helper_heap app];
    repeat (apply below_cons;[|lia]);(eapply below_later;[exact B|lia]).
Qed.

Lemma helper_operator : forall M two n o F a b,
  fetch (helper_heap M two n o F a b) (at_cell n) = Some (op_value o).
Proof.
  intros M [] n o F a b;cbn [helper_heap app];unfold at_cell;
    repeat (rewrite fetch_there by (cbn [root];lia));rewrite fetch_here;reflexivity.
Qed.

Lemma helper_format : forall M two n o F a b,
  fetch (helper_heap M two n o F a b) (at_cell (S n)) = Some (V_fmt F).
Proof.
  intros M [] n o F a b;cbn [helper_heap app];unfold at_cell;
    repeat (rewrite fetch_there by (cbn [root];lia));rewrite fetch_here;reflexivity.
Qed.

(* What the declaration reads: the format, in the frame of the parameters. *)
Lemma helper_reads_format : forall M two n o F a b,
  fmt_read (helper_locals two n) (helper_heap M two n o F a b) (at_cell (S n)) F.
Proof.
  intros M two n o F a b.
  split;[exists (REnum E_FloatFormat);left;destruct two;reflexivity|].
  exact (helper_format M two n o F a b).
Qed.

(* The object of `type`. Evaluating Type::floating takes one cell number and
   the object the next, so the call is reached two numbers above the
   parameters, with the type in the newest cell. *)
Definition type_cell two n := S (helper_next two n).
Definition typed_next two n := S (type_cell two n).
Definition typed_locals two n : environment :=
  ("type",BObj (RClass C_Type) (at_cell (type_cell two n))) :: helper_locals two n.
Definition typed_heap (H : heap) two n t : heap := (type_cell two n,Cell 0 t) :: H.
Definition typed_live M two n o F x y :=
  typed_heap (helper_live M two n o F x y) two n (enc_ty (TFloat F)).
Definition typed_taken M two n o F :=
  typed_heap (helper_spent M two n o F) two n (enc_ty (TFloat F)).
Definition typed_spent M two n o F := typed_heap (helper_spent M two n o F) two n VMoved.

(* What the declaration does to the rest of the block: the initializer is
   evaluated and converted, and the rest runs with `type` bound to a new object
   that holds the result and is gone when the rest is done. *)
Definition typed_cell {A} E sc env (rest : environment -> exec A) : exec A :=
  v <- (r <- kernel_eval E sc env float_type_expr ; into E kernel_layout (RClass C_Type) r) ;
  with_cell v (fun c => rest (("type", BObj (RClass C_Type) c) :: env)).

Lemma type_plain : destructor kernel_tables (RClass C_Type) = None.
Proof. vm_compute. reflexivity. Qed.

(* The binding is the one the declaration of the text makes: in a scope where
   `Type` names the kernel's class, which helper_type shows for both helpers,
   the statement is typed_cell. *)
Theorem helper_declares : forall E sc kind current two n (k : environment -> exec control),
  resolved kernel_names sc (TyName "Type" []) = Some (RClass C_Type) ->
  exec_stmt kernel_names kernel_global kernel_layout E kernel_tables (kernel E) sc kind current
    (helper_locals two n) helper_declaration k = typed_cell E sc (helper_locals two n) k.
Proof.
  intros * Resolved. unfold helper_declaration, float_type_expr. rewrite exec_declaration.
  unfold plain_declaration.
  change (is_reference (TyName "Type" [])) with false. cbv beta iota.
  assert (Local : local_type kernel_names sc (helper_locals two n) (TyName "Type" []) =
      Some (RClass C_Type)).
  { unfold local_type. destruct two; exact Resolved. }
  rewrite Local. unfold with_object. rewrite type_plain. reflexivity.
Qed.

Lemma type_into : forall E F d s,
  into E kernel_layout (RClass C_Type) (RVal (enc_ty (TFloat F))) d s =
    Some (Returned s (enc_ty (TFloat F))).
Proof. intros E F d s. reflexivity. Qed.

(* Once the type has been computed, the rest runs in the frame of the call and
   the object of `type` is released whatever it then holds. *)
Lemma typed_cell_runs : forall A E sc M two n o F x y (body : environment -> exec A) l,
  (forall d, l <= d ->
    kernel_eval E sc (helper_locals two n) float_type_expr d
      (State (helper_live M two n o F x y) (helper_next two n)) =
    Some (Returned (State (helper_live M two n o F x y) (S (helper_next two n)))
      (RVal (enc_ty (TFloat F))))) ->
  forall d, l <= d ->
  typed_cell E sc (helper_locals two n) body d
    (State (helper_live M two n o F x y) (helper_next two n)) =
  match body (typed_locals two n) d (State (typed_live M two n o F x y) (typed_next two n)) with
  | Some (Returned t r) =>
      match release (type_cell two n) t with
      | Some t' => Some (Returned t' r) | None => Some Undefined end
  | Some (Raised t e) =>
      match release (type_cell two n) t with
      | Some t' => Some (Raised t' e) | None => Some Undefined end
  | r => r
  end.
Proof.
  intros * Step d Ge. unfold typed_cell. unfold chain at 1. unfold chain at 1.
  rewrite (Step d Ge). cbv beta iota. rewrite type_into. cbv beta iota. reflexivity.
Qed.

Lemma helper_move_names : forall two n, move_names (typed_locals two n) two (helper_places two n).
Proof.
  intros [] n;split;[reflexivity| |reflexivity|].
  - exists (at_cell (S (S n))),(at_cell (S (S (S n)))).
    split;[reflexivity|]. split;exists (RClass C_Term);left;reflexivity.
  - exists (at_cell (S (S n))). split;[reflexivity|]. exists (RClass C_Term). left. reflexivity.
Qed.

Theorem helper_input : forall two n,
  moving_input (typed_locals two n) two (at_cell n) (at_cell (type_cell two n)) (helper_places two n).
Proof.
  intros two n. split;[exists (REnum E_FloatOp);left;destruct two;reflexivity|].
  split;[exists (RClass C_Type);left;reflexivity|]. exact (helper_move_names two n).
Qed.
