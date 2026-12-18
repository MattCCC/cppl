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
  NativeKernelGuardBindingOrder NativeKernelInterleavedGuards NativeKernelCombinedBindings.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope exec_scope.
Local Open Scope list_scope.

(* Factor the binding prefix out of a checker frame with selected
   recursive calls, table evaluations and substitution traversals. *)
Definition guard_parameters (E : platform) (pick tables traversal : selection) (h : nat) (a b c d e f : place) : signature.
Proof.
  let src := eval lazy beta iota zeta delta [routed_guard routed_frames routed_frame routed_calls] in
    (routed_guard E pick tables traversal (S h) (RLoc a) (RLoc b) (RLoc c) (RLoc d) (RLoc e) (RLoc f)
      (RVal (VInt (KI 32) 0))) in
  let ps := read_refs src in refine (Signature ps (seven _));
    intros x y z u v w i; guard_continuation src [x; y; z; u; v; w] i.
Defined.

Lemma guard_source : forall E pick tables traversal h a b c d e f,
  routed_guard E pick tables traversal (S h) (RLoc a) (RLoc b) (RLoc c) (RLoc d) (RLoc e) (RLoc f)
      (RVal (VInt (KI 32) 0)) =
    source_bindings E (guard_parameters E pick tables traversal h a b c d e f).
Proof. reflexivity. Qed.

Lemma wp_initializers : forall E pick p args Q X s,
  initializers E (references p) args =
    Some (entries E kernel_layout (references p) (VInt (KU 32) 0)) ->
  below (next s) (memory s) -> wp (source_bindings E p) Q X s ->
  wp (initialize_guard E pick p args) Q X s.
Proof.
  intros E pick p args Q X s Inputs Bound [o [[n End] Good]].
  exists o. split; [|exact Good]. exists n. intros d Enough.
  unfold initialize_guard. rewrite Inputs.
  change (selected_bindings E pick p d s = Some o).
  unfold selected_bindings. specialize (End d Enough). unfold source_bindings in End.
  rewrite parameter_order; [exact End|exact Bound|].
  rewrite End. intros Bad. injection Bad as Eq. subst o. exact Good.
Qed.

Definition initialized_root E pick tables traversal h choose types
    (a b c d e f g : rv) : exec rv :=
  match a, b, c, d, e, f, g with
  | RLoc x, RLoc y, RLoc z, RLoc u, RLoc v, RLoc w, RVal (VInt (KI 32) 0) =>
      initialize_guard E choose (guard_parameters E pick tables traversal h x y z u v w)
        (guard_arguments E (kernel E) (evidence_names types x y z u v w) 1)
  | _, _, _, _, _, _, _ => undefined
  end.

Theorem initialized_at_zero : forall E pick tables traversal h choose types e,
  frame_case (routed_frames E pick tables traversal (S h)) e ->
  at_zero (initialized_root E pick tables traversal h choose types) e.
Proof.
  intros E pick tables traversal h choose types e Case ds L a l p q k d P N n Q X S0 Gb Fb Ab Gc Fc Ac KQ KE.
  pose proof (routed_root E pick tables traversal h e Case ds L a l p q k d P N n Q X S0 Gb Fb Ab Gc Fc Ac KQ KE) as Run.
  rewrite guard_source in Run.
  cbn [initialized_root]. eapply wp_initializers; [reflexivity|exact (proj1 S0)|exact Run].
Qed.
