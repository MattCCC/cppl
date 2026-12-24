From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import IntFacts FloatFacts NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxReadOrder
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxEquations NativeCxxSimpleCalls NativeKernelProgram
  NativeKernelEntryOrder NativeKernelCallSites NativeCxxSingleAction NativeCxxSparseOrder
  NativeKernelSparseCalls Syntax NativeKernelObjects NativeKernelEncoding NativeKernelLogic
  NativeKernelFloatFactTerms NativeKernelIntFactTerms NativeKernelVariableOrder NativeKernelFactOrder NativeCxxSparseFailure
  NativeKernelFieldOrder NativeCxxMoveNames NativeCxxMoveOrder NativeKernelMoveOrder NativeKernelReturnOrder
  NativeKernelVariableClock NativeCxxTimedArguments NativeKernelVariableTiming NativeKernelCompletedOrder NativeKernelDepth
  NativeCxxFrames NativeKernelBoxes NativeKernelObserverTruth NativeKernelObserverBox NativeKernelObserverPlaces NativeKernelObserverOrder NativeKernelCallCoverage
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
From CppL Require Import NativeKernelFloatFactoryStrategy NativeKernelFactoryRoutes NativeKernelFloatFactoryResults NativeKernelIntegerFactoryParts NativeKernelPremiseHeap NativeKernelPremisePlaces NativeKernelPredicateLiteral.
From CppL Require Import NativeKernelDynamicSchedule.
From CppL Require Import NativeKernelDynamicParts.
From CppL Require Import NativeKernelNanLocals NativeKernelScaleSites NativeKernelRowOwners.
From CppL Require Import NativeKernelNanSites.
From CppL Require Import NativeKernelNanTests.
From CppL Require Import NativeKernelNanPlans NativeKernelNestedRowResults.
From CppL Require Import NativeKernelNanCases.
From CppL Require Import NativeKernelPredicatePartition NativeKernelScalePartition NativeKernelPredicateSelection NativeKernelCheckPartition.
From CppL Require Import NativeKernelNanPartition NativeKernelPairReplay NativeKernelTwoEvaluations NativeKernelBracedInteger NativeKernelRecursiveExits NativeKernelQuantifierMove.
From CppL Require Import NativeKernelQuantifierSites NativeKernelMaskedOperand.
From CppL Require Import NativeKernelQuantifierReads.
From CppL Require Import NativeKernelQuantifierTail NativeKernelFactoryTypeCalls.
From CppL Require Import NativeKernelQuantifierAction NativeKernelSpendingOrders NativeKernelSpendingTrials.
From CppL Require Import NativeKernelQuantifierReplay.
From CppL Require Import NativeKernelQuantifierFinish NativeKernelPredicateRuns.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition ints_quant (triple : bool) := if triple then ints "all3" 0 else ints "all2" 0.
Definition quant_metadata triple :=
  match kernel_function (ints_quant triple) with
  | Some f => Some (fn_params f,fn_body f,resolved kernel_names (scope_of f) (TyName "Type" []))
  | None => None end.

Definition quant_parameters :=
  [Param (TyRef (TyConst (TyName "IntType" []))) "t";Param (TyName "Proposition" []) "p"].
(* The text names the statement under the outer binder before the call that
   binds it. *)
Definition quant_declaration triple := SDecl (TyName "Proposition" []) "inner" (IEq (quant_action triple)).
Definition quant_stmt triple :=
  SBlock (SSeq (quant_declaration triple)
    (SReturn (Some (ECall (EFunction universal_id) quant_args)))).

Lemma quant_parsed : forall triple, quant_metadata triple =
  Some (quant_parameters,Some (quant_stmt triple),Some (RClass C_Type)).
Proof. intros [];vm_compute;reflexivity. Qed.

Theorem quant_source : forall triple, exists f,
  kernel_function (ints_quant triple) = Some f /\ fn_params f = quant_parameters /\
  fn_body f = Some (quant_stmt triple) /\ type_resolves (scope_of f).
Proof.
  intros triple. pose proof (quant_parsed triple) as Parsed. unfold quant_metadata in Parsed.
  destruct (kernel_function (ints_quant triple)) as [f|];[|discriminate].
  exists f. injection Parsed as A B C. exact (conj eq_refl (conj A (conj B C))).
Qed.

(* In the scope of each of the two the declared type is the kernel's Proposition. *)
Definition declares_proposition sc :=
  resolved kernel_names sc (TyName "Proposition" []) = Some (RClass C_Proposition).

Theorem quant_class : forall triple f,
  kernel_function (ints_quant triple) = Some f -> declares_proposition (scope_of f).
Proof.
  intros triple f Find.
  assert (Named : match kernel_function (ints_quant triple) with
      | Some f => resolved kernel_names (scope_of f) (TyName "Proposition" [])
      | None => None end = Some (RClass C_Proposition)) by (destruct triple;vm_compute;reflexivity).
  rewrite Find in Named. exact Named.
Qed.

Definition quant_env a b : environment :=
  [("p",BObj (RClass C_Proposition) b);("t",BRef (RClass C_IntType) a)].

Lemma quant_parameter : forall M n a w s, below n M -> fetch M a = Some (V_int w s) ->
  quant_local (quant_env a (at_cell n)) M a n w s.
Proof.
  intros * B Get. split.
  - split;[exists (RClass C_IntType);now right|].
    split;[exists (RClass C_Proposition);now left|reflexivity].
  - split;[exact (Nat.lt_neq _ _ (fetch_root M n a _ Get B))|exact Get].
Qed.

Lemma release_moved : forall M n P (k : place -> exec rv) v,
  wp (k (at_cell n)) (moved_result M n 0 (S n) v) (moved_exception M n 0 (S n))
    (State (quant_heap M n 0 P) (S n)) ->
  pure (with_cell (enc_of_prop P) k) M n (eq v) only_allocation.
Proof.
  intros * [[[N j] x|[N j] ex| |] [[d End] Good]];try contradiction;
    destruct Good as [Memory [Size H]];cbn [memory next] in *;subst N.
  - exists (Returned (State M j) x). split.
    + exists d. intros m Ge. unfold with_cell. cbn [next memory].
      unfold quant_heap in End. rewrite End by assumption. unfold release. cbn [spent_heap memory next]. now rewrite Nat.eqb_refl.
    + split;[reflexivity|]. split;[cbn;lia|now symmetry].
  - exists (Raised (State M j) ex). split.
    + exists d. intros m Ge. unfold with_cell. cbn [next memory].
      unfold quant_heap in End. rewrite End by assumption. unfold release. cbn [spent_heap memory next]. now rewrite Nat.eqb_refl.
    + split;[reflexivity|]. split;[cbn;lia|exact H].
Qed.

(* The locals after the declaration: `inner` is a new object above the rest. *)
Definition named_env c env : environment := ("inner",BObj (RClass C_Proposition) c) :: env.

(* What the declaration `Proposition inner = m;` does to the rest of the block:
   m is run and what it gives becomes the object, and the rest runs with `inner`
   bound to it. The object is gone when the rest is done, on both ways out. *)
Definition named_statement {A} E env (m : exec rv) (rest : environment -> exec A) : exec A :=
  v <- (r <- m ; into E kernel_layout (RClass C_Proposition) r) ;
  with_cell v (fun c => rest (named_env c env)).

Lemma proposition_plain : destructor kernel_tables (RClass C_Proposition) = None.
Proof. vm_compute. reflexivity. Qed.

(* The binding is the one the declaration of the text makes. *)
Theorem quant_declares : forall E sc kind current a b triple (k : environment -> exec control),
  declares_proposition sc ->
  exec_stmt kernel_names kernel_global kernel_layout E kernel_tables (kernel E) sc kind current
    (quant_env a b) (quant_declaration triple) k =
  named_statement E (quant_env a b)
    (recursive_source E sc (quant_env a b) (quant_inner triple) (quant_tail triple)) k.
Proof.
  intros * Resolved. unfold quant_declaration, quant_action. rewrite exec_declaration.
  unfold plain_declaration.
  change (is_reference (TyName "Proposition" [])) with false. cbv beta iota.
  assert (Local : local_type kernel_names sc (quant_env a b) (TyName "Proposition" []) =
      Some (RClass C_Proposition)) by exact Resolved.
  rewrite Local. unfold with_object. rewrite proposition_plain. reflexivity.
Qed.

Lemma block_returns : forall N global layout E T call sc kind current env s f es k,
  exec_stmt N global layout E T call sc kind current env
    (SBlock (SSeq s (SReturn (Some (ECall f es))))) k =
  then_ (exec_stmt N global layout E T call sc kind current env s (fun names =>
      r <- NativeCxxSemantics.eval N global layout E T call sc names (ECall f es) ;
      finish layout E kind r))
    (k env).
Proof. reflexivity. Qed.

(* The whole body: the two calls, the second with the object of the first. *)
Theorem quant_block_runs : forall E sc kind current a b triple (k : environment -> exec control),
  declares_proposition sc ->
  exec_stmt kernel_names kernel_global kernel_layout E kernel_tables (kernel E) sc kind current
    (quant_env a b) (quant_stmt triple) k =
  then_ (named_statement E (quant_env a b)
      (recursive_source E sc (quant_env a b) (quant_inner triple) (quant_tail triple))
      (fun names => r <- recursive_source E sc names universal_id quant_args ;
         finish kernel_layout E kind r))
    (k (quant_env a b)).
Proof.
  intros * Resolved. unfold quant_stmt. rewrite block_returns.
  rewrite (quant_declares E sc kind current a b triple _ Resolved).
  unfold recursive_source. reflexivity.
Qed.

Lemma statement_into : forall E P d s,
  into E kernel_layout (RClass C_Proposition) (RVal (enc_of_prop P)) d s =
    Some (Returned s (enc_of_prop P)).
Proof. intros E P d s. reflexivity. Qed.

(* After the call that made the statement the outer call finds it in the newest
   cell, with the object of `p` moved from below it. *)
Lemma quant_named : forall env M a i g w s j k,
  below j M -> i < j -> j <= k -> quant_local env M a i w s ->
  outer_local (named_env (at_cell k) env) (spent_heap M i g) a k w s /\
  below k (spent_heap M i g).
Proof.
  intros * B L Le [[[ty Name] [_ Clear]] [Other Get]].
  assert (Fresh : below k (spent_heap M i g)).
  { exact (below_later _ _ _ (below_cons j i (Cell g VMoved) M B L) Le). }
  assert (Read : fetch (spent_heap M i g) a = Some (V_int w s)).
  { unfold spent_heap. rewrite fetch_there by exact Other. exact Get. }
  split;[|exact Fresh]. split.
  - split;[exists ty;exact Name|].
    split;[exists (RClass C_Proposition);left;reflexivity|exact Clear].
  - split;[exact (Nat.lt_neq _ _ (fetch_root _ k a _ Read Fresh))|exact Read].
Qed.
