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
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelFloatFactoryStrategy NativeKernelFloatFactorySites NativeKernelFloatFactoryCalls NativeKernelFloatFactoryComplete NativeKernelFloatFactoryResults NativeKernelBuilderGrammar NativeKernelTypedFloatParts NativeKernelTypedFloatBuilder NativeKernelTypedFloatSites NativeKernelRowClasses NativeKernelIntegerFactoryParts NativeKernelIntegerFactoryLiterals NativeKernelIntegerFactoryNames NativeKernelIntegerFactorySteps NativeKernelIntegerFactoryProps NativeKernelIntegerFactoryShape NativeKernelIntegerFactoryCheck NativeKernelIntegerFactoryWidths NativeKernelIntegerFactoryLive NativeKernelRowOwners NativeKernelFactoryTypeCalls NativeKernelFactoryDisjunction NativeKernelFactoryRoutes NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition need_zero sc e :=
  match integer_atom sc e with Some ZeroCell => true | _ => false end.

Definition guarded_atom allow sc e :=
  if negb allow && need_zero sc e then None else integer_atom sc e.

Definition zero_at env M q w s :=
  cell_named env "zero" q /\ gives M (RLoc q) (enc_of_term (Lit w s 0)).

Lemma unguarded_name : forall E sc env M n p q w s x a,
  int_type_frame env M p w s -> primitive_clear env ->
  (a = ZeroCell -> zero_at env M q w s) -> integer_name sc x = Some a ->
  live_int_part M q w s a /\ supply E sc env M n (EId x []) (int_result w s p q a).
Proof.
  intros * [TypeAt _] Clear Z H. unfold integer_name in H.
  destruct (String.eqb x "t") eqn:One.
  - apply String.eqb_eq in One. subst. injection H as <-.
    split; [split; [exact I|discriminate]|]. apply cell_supplies; [discriminate|exact TypeAt].
  - destruct (String.eqb x "zero") eqn:Two.
    + apply String.eqb_eq in Two. subst. injection H as <-.
      destruct (Z eq_refl) as [Cell Good]. split; [split; [exact I|auto]|].
      apply cell_supplies; [discriminate|exact Cell].
    + destruct (recognize_primitive sc x) eqn:Op; [|discriminate]. injection H as <-.
      split; [split; [exact I|discriminate]|now apply recognize_primitive_sound].
Qed.

Theorem guarded_atom_valid : forall E sc env M n p q w s allow,
  below n M -> int_type_frame env M p w s -> primitive_clear env ->
  (allow = true -> zero_at env M q w s) ->
  forall e a, guarded_atom allow sc e = Some a ->
  live_int_part M q w s a /\ supply E sc env M n e (int_result w s p q a).
Proof.
  intros * B Frame Clear Live e a H. unfold guarded_atom in H.
  destruct (negb allow && need_zero sc e) eqn:Gate; [discriminate|].
  assert (Safe : a = ZeroCell -> zero_at env M q w s).
  { intros ->. apply Live. unfold need_zero in Gate. rewrite H in Gate.
    now destruct allow. }
  unfold integer_atom in H.
  destruct (int_brace sc e) eqn:Brace.
  { injection H as <-. destruct Frame as [Cell [Read _]].
    split; [split; [exact I|discriminate]|exact (int_brace_supply E sc env M n p w s e Cell Read Brace)]. }
  destruct (variable_argument e) eqn:Var.
  - destruct (variable_form _ Var) as [i [z [-> Index]]]. injection H as <-.
    destruct (variable_correct E sc env M n p i z B Index) as [Fit Ready].
    split; [split; [exact Fit|discriminate]|exact Ready].
  - destruct e; try discriminate.
    + repeat lazymatch type of H with
      | (match ?x with _ => _ end) = _ => destruct x; try discriminate
      end. injection H as <-. destruct (int_one_valid E sc env M n p q w s) as [Fit Ready].
      split; [split; [exact Fit|discriminate]|exact Ready].
    + destruct l; try discriminate. exact (unguarded_name E sc env M n p q w s _ _ Frame Clear Safe H).
    + repeat lazymatch type of H with
      | (if Z.eqb ?z 1 then _ else _) = _ =>
         destruct (Z.eqb z 1) eqn:One; [apply Z.eqb_eq in One; subst z|discriminate]
      | (match ?x with _ => _ end) = _ => destruct x; try discriminate
      end. injection H as <-. destruct (int_minus_one_valid E sc env M n p q w s) as [Fit Ready].
      split; [split; [exact Fit|discriminate]|exact Ready].
Qed.

Fixpoint reads_zero d sc e :=
  match integer_atom sc e with
  | Some ZeroCell => true | Some _ => false
  | None =>
    match d,e with
    | S fuel, ECall (EFunction _) es => existsb (reads_zero fuel sc) es
    | _,_ => false end
  end.

Definition needs_local f (entry : site) :=
  reads_zero 17 (scope_of f) (ECall (EFunction (fst entry)) (snd entry)).

Definition integer_reads id f := filter (needs_local f) (integer_sites id f).

Definition integer_no_zero id f := filter (fun e => negb (needs_local f e)) (integer_sites id f).

Theorem zero_owners : owner_sizes (fun _ => integer_reads) = [("int_row",9)].
Proof. vm_compute. reflexivity. Qed.

Theorem zero_counts :
  (length (by_function integer_reads), length (by_function integer_no_zero)) = (9,12).
Proof. vm_compute. reflexivity. Qed.
