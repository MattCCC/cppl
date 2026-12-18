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
  NativeKernelGuardBindingOrder NativeKernelInterleavedGuards NativeKernelCombinedBindings NativeKernelInitializedRoot.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope exec_scope.
Local Open Scope list_scope.

(* The validation guard does not read the proof parameter. Recover
   precisely the environment it needs and show that retaining the
   proof binding makes no difference, even before running the body. *)
Definition validation_inputs types ctx l p lim :=
  [("locals", BObj (locals_type types) l); ("limits", BRef (limits_type types) lim);
   ("proposition", BRef (goal_type types) p); ("context", BRef (context_type types) ctx)].

Definition initialized_validator E pick types (a b c d depth : rv) : exec rv :=
  match a, b, c, d, depth with
  | RLoc x, RLoc y, RLoc z, RLoc w, RVal (VInt (KI 32) 0) =>
      fun j => match j with
      | 0 => diverge 0
      | S i => initialize_guard E pick (validation_parameters E (kernel_at E i) x y z w)
           (guard_arguments E (kernel_at E (S i)) (validation_inputs types x y z w) 0) (S i)
      end
  | _, _, _, _, _ => undefined
  end.

Lemma proof_unused : forall E pick types a b c k d,
  initialized_validator E pick types (RLoc a) (RLoc b) (RLoc c) (RLoc d) (RVal (VInt (KI 32) 0)) =
    evaluate_validation E pick types a b c k d.
Proof. reflexivity. Qed.

Definition validation_order E (validator : rv -> rv -> rv -> rv -> rv -> exec rv) :=
  forall a b c d Q X s, below (next s) (memory s) ->
  wp (kernel E (check_function "validate_proposition" 0)
     [RLoc a; RLoc b; RLoc c; RLoc d; RVal (VInt (KI 32) 0)]) Q X s ->
  wp (validator (RLoc a) (RLoc b) (RLoc c) (RLoc d) (RVal (VInt (KI 32) 0))) Q X s.

Lemma validator_order : forall E pick types,
  validation_order E (initialized_validator E pick types).
Proof.
  intros E pick types a b c d Q X s Bound [o [Run Good]].
  exists o. split; [|exact Good].
  rewrite (proof_unused E pick types a b c a d).
  eapply interleaved_validation; [exact Bound|intros ->; exact Good|exact Run].
Qed.

Definition both_guards E (validator : rv -> rv -> rv -> rv -> rv -> exec rv) guard
    (i : positive) args : exec rv :=
  if Pos.eqb i (check_function "validate_proposition" 0) then
    match args with
    | [a;b;c;d;e] => validator a b c d e
    | _ => undefined
    end
  else with_guard E guard i args.

Example missing_guard_argument : forall E validator guard a b c d,
  both_guards E validator guard (check_function "validate_proposition" 0) [a;b;c;d] = undefined.
Proof. reflexivity. Qed.
