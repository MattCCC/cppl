(* Evaluate and bind the public validation arguments in any order.
   The recursive bound is read from the proposition in the caller's store. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Checker Certificate Linear Normalize CheckedSubstitution KernelFuel EvidenceReplay
  NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics
  NativeCxxLogic NativeCxxFrames NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues
  NativeKernelTrees NativeKernelLogic NativeKernelTypes NativeKernelBoxes NativeKernelInterface NativeKernelSubstitution
  NativeKernelTerms NativeKernelDescriptions NativeKernelPropositions
  NativeKernelEvidence NativeTypeAdmission NativeKernelChecker NativeKernelSizes NativeKernelUnder NativeKernelValidation
  NativeKernelRefutes NativeKernelContextAgreement KernelEntry NativeObligations NativeKernelSoundness
  NativeCxxPlatform NativeCxxOperandSelection NativeKernelGuardSelection NativeKernelGuardProducts
  NativeKernelAcceptance NativeKernelSelectedGuard NativeKernelOrderedEntry NativeKernelOrderedPublication NativeKernelRecursiveFrame NativeKernelChildCases
  NativeKernelRecursiveEntry NativeKernelRecursiveEvidence NativeKernelFacts
  NativeKernelRepresentation NativeKernelCheckRefinement NativeKernelFrameBufferPublication
  NativeKernelRecursivePublication NativeKernelFrameWalks NativeKernelRoutedEvidence NativeKernelRoutedPublication
  NativeCxxOperands NativeCxxParameterCell NativeCxxParameterOrder NativeKernelGuardParameters
  NativeKernelGuardBindingOrder NativeKernelInterleavedGuards NativeKernelCombinedBindings NativeKernelInitializedRoot
  NativeKernelInitializedValidator NativeKernelCombinedEntry NativeKernelBranchOrder NativeKernelWalkInputs NativeKernelMotiveInput NativeKernelValidationFrames.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope exec_scope.
Local Open Scope list_scope.

Definition query_parameters (E : platform) (pick : selection) (h : nat) (a b c d : place) : signature.
Proof.
  let src := eval lazy beta iota zeta delta [validation_layer validation_program] in
    (validation_layer E (Some pick) (validation_frames E pick h)
      [RLoc a; RLoc b; RLoc c; RLoc d; RVal (VInt (KI 32) 0)]) in
  let ps := read_refs src in refine (Signature ps (five _));
    intros x y z u i; guard_continuation src [x; y; z; u] i.
Defined.

Lemma query_source : forall E pick h a b c d,
  validation_frames E pick (S h)
    [RLoc a; RLoc b; RLoc c; RLoc d; RVal (VInt (KU 32) (Z.of_nat 0))] =
  source_bindings E (query_parameters E pick h a b c d).
Proof. reflexivity. Qed.

Definition initialized_queries E pick choose types (a b c d depth : rv) : exec rv :=
  match a, b, c, d, depth with
  | RLoc x, RLoc y, RLoc z, RLoc w, RVal (VInt (KI 32) 0) =>
      with_input_height c (fun h =>
        initialize_guard E choose (query_parameters E pick h x y z w)
          (guard_arguments E (kernel E) (validation_inputs types x y z w) 0))
  | _, _, _, _, _ => undefined
  end.

Lemma enter_queries : forall c f N n Q X,
  wp (f (S (argument_nodes N c))) Q X (State N n) ->
  wp (with_input_height c f) Q X (State N n).
Proof.
  intros c f N n Q X (o & End & Post). exists o. split; [exact End | exact Post].
Qed.

Theorem queries_at_zero : forall E pick choose types P,
  validation_at_zero (initialized_queries E pick choose types) P.
Proof.
  intros E pick choose types P ds L a l p d N n Q X S0 G F A KQ KX.
  unfold initialized_queries. apply enter_queries.
  set (h := S (argument_nodes N (RLoc p))).
  eapply wp_initializers; [reflexivity | exact (proj1 S0) |].
  rewrite <- query_source.
  assert (Size : native_prop_size P < S h).
  { unfold h. rewrite (given_nodes _ _ _ G). pose proof (validation_height P). lia. }
  exact (invoke_validation _ _ (validate_with_queries describe_kind_holds E pick (S h))
    ds L [] (RLoc a) l (RLoc p) (RLoc d) 0 P N n Q X Size S0 G F A ltac:(cbn; lia) KQ KX).
Qed.

Example nonzero_validation_entry : forall E pick choose types a b c d,
  initialized_queries E pick choose types a b c d (RVal (VInt (KI 32) 1)) = undefined.
Proof. intros E pick choose types [] [] [] []; reflexivity. Qed.
