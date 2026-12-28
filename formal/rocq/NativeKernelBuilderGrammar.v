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
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelFloatFactoryStrategy NativeKernelFloatFactorySites NativeKernelFloatFactoryCalls NativeKernelFloatFactoryComplete NativeKernelFloatFactoryResults NativeKernelFactoryDisjunction NativeKernelFactoryRoutes NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* A grammar supplies two checks, one for leaves and one for the
   resolved callee and the already checked operands. Its soundness
   obligations mention the interpreter and the actual caller heap. *)
Section Grammar.
Context {A : Type}.
Variable atom : expr -> option A.
Variable combine : positive -> list A -> option A.

Fixpoint scan_args (scan : expr -> option A) es :=
  match es with
  | [] => Some []
  | e::tail =>
    match scan e, scan_args scan tail with
    | Some a, Some args => Some (a::args)
    | _,_ => None end
  end.

Fixpoint scan_call d e :=
  match atom e with
  | Some a => Some a
  | None =>
    match d,e with
    | S fuel, ECall (EFunction i) es =>
      match scan_args (scan_call fuel) es with
      | Some args => combine i args
      | None => None end
    | _,_ => None end
  end.

Lemma scan_args_exact : forall scan es args, scan_args scan es = Some args <->
  Forall2 (fun e a => scan e = Some a) es args.
Proof.
  intros scan es args. split.
  - revert args. induction es as [|e es IH]; cbn [scan_args]; intros args H.
    + injection H as <-. constructor.
    + destruct (scan e) eqn:One; [|discriminate].
      destruct (scan_args scan es); [|discriminate]. injection H as <-.
      constructor; [exact One|now apply IH].
  - intros H. induction H; [reflexivity|]. cbn [scan_args]. now rewrite H, IHForall2.
Qed.

Context (E : platform) (sc : scope) (env : environment).
Fixpoint run_builder d (pick : row_strategy) path e : exec rv :=
  let original := act (fact_arg E sc env e) in
  match atom e with
  | Some _ => original
  | None =>
    match d,e with
    | S fuel, ECall (EFunction i) es =>
      pick path i (row_children (run_builder fuel pick) path 0 es) (kernel E i)
    | _,_ => original end
  end.

Context (M : heap) (n : nat) (fits : A -> Prop) (value_of : A -> rv).

Definition checked_tree d e a := fits a /\ forall pick path, strategy_ok pick ->
  scheduled_fact E sc env M n e (value_of a) (run_builder d pick path e).

Lemma checked_children : forall d es args, Forall2 (checked_tree d) es args ->
  Forall fits args /\ forall pick path pos, strategy_ok pick ->
  scheduled_list E sc env M n es (map value_of args) (row_children (run_builder d pick) path pos es).
Proof.
  intros * Good. induction Good as [|e a es args [Fit First] _ [Rest More]].
  - split; [constructor|intros;constructor].
  - split; [now constructor|]. intros pick path pos OK. cbn [row_children map].
    constructor; [apply First|apply More]; exact OK.
Qed.

Hypothesis atoms : forall e a, atom e = Some a ->
  fits a /\ supply E sc env M n e (value_of a).
Hypothesis combines : forall i args a, combine i args = Some a -> Forall fits args ->
  fits a /\ factory_units E M n i (map value_of args) (value_of a).

Theorem scan_call_sound : forall d e a, scan_call d e = Some a -> checked_tree d e a.
Proof.
  induction d as [|d IH]; intros e a Check; cbn [scan_call] in Check;
    unfold checked_tree; cbn [run_builder]; destruct (atom e) eqn:Leaf;
    try discriminate; try (injection Check as <-; destruct (atoms _ _ Leaf) as [Fit Ready];
      split; [exact Fit|intros;now apply UseSource]).
  destruct e; try discriminate. destruct e; try discriminate.
  destruct (scan_args _ _) as [args|] eqn:Args; [|discriminate].
  assert (Ready : Forall2 (checked_tree d) l args).
  { clear Check Leaf. apply scan_args_exact in Args. induction Args; constructor; auto. }
  destruct (checked_children _ _ _ Ready) as [Sizes Children].
  destruct (combines _ _ _ Check Sizes) as [Valid Body]. split; [exact Valid|].
  intros pick path OK. specialize (Children pick path 0 OK).
  match goal with
  | |- scheduled_fact _ _ _ _ _ _ _ (pick _ ?i ?us _) =>
    destruct (OK path i us) as [order Plan];
    exact (OrderNode _ _ _ _ _ _ _ _ _ _ _ _ Children Body Plan)
  end.
Qed.

Theorem scan_list_sound : forall d es args, scan_args (scan_call d) es = Some args ->
  Forall fits args /\ forall pick path pos, strategy_ok pick ->
  scheduled_list E sc env M n es (map value_of args) (row_children (run_builder d pick) path pos es).
Proof.
  intros * Check. apply checked_children. apply scan_args_exact in Check.
  induction Check; constructor; auto. now apply scan_call_sound.
Qed.
End Grammar.
