(* Initialize the selected frame using its captured parameter list.
   Read the reflexivity tag and evidence depth before binding the
   arguments. The mathematical evidence never chooses the branch. *)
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
  NativeKernelInitializedValidator NativeKernelCombinedEntry NativeKernelBranchOrder NativeKernelBranchEvidence
  NativeKernelQueryFrame NativeKernelNestedQueries NativeKernelWalkInputs NativeKernelEvidenceBound
  NativeKernelSystemFrame NativeKernelSystemQueries NativeKernelLiveEntry NativeKernelNestedResults
  NativeKernelNormalizerWrapper NativeKernelEqualityFrame NativeKernelNormalChecks.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope exec_scope.
Local Open Scope list_scope.

Definition equality_parameters (E : platform) (pick tables traversal : selection)
    (child target : list rv -> exec rv) (a b c d e f : place) : signature.
Proof.
  let src := eval lazy beta iota zeta delta [equality_frame] in
    (equality_frame E pick child (nested_float_call E tables) (nested_int_call E tables)
      (Some traversal) target
      [RLoc a; RLoc b; RLoc c; RLoc d; RLoc e; RLoc f; RVal (VInt (KI 32) 0)]) in
  let ps := read_refs src in refine (Signature ps (seven _));
    intros x y z u v w i; guard_continuation src [x; y; z; u; v; w] i.
Defined.

Definition normal_parameters E pick tables traversal child normalize (tag : bool) order active linear :=
  if tag then equality_parameters E pick tables traversal child (normalize E)
  else system_parameters E pick tables traversal child order active linear.

Theorem normal_source : forall E pick tables traversal child normalize tag order active linear a b c d e f,
  normal_frame E pick tables traversal child normalize tag order active linear
    [RLoc a; RLoc b; RLoc c; RLoc d; RLoc e; RLoc f; RVal (VInt (KU 32) (Z.of_nat 0))] =
  source_bindings E (normal_parameters E pick tables traversal child normalize tag order active linear a b c d e f).
Proof. intros. destruct tag; [reflexivity|apply system_source]. Qed.

Definition initialized_normal E pick tables traversal choices queries linear normalize choose types
    (a b c d e f g : rv) : exec rv :=
  match a, b, c, d, e, f, g with
  | RLoc x, RLoc y, RLoc z, RLoc u, RLoc v, RLoc w, RVal (VInt (KI 32) 0) =>
      fun j s =>
        let h := argument_nodes (memory s) (RLoc v) in
        initialize_guard E choose
          (normal_parameters E pick tables traversal
            (normal_checks E pick tables traversal choices queries linear normalize h)
            normalize (equality_argument (memory s) (RLoc v))
            (branch_choice choices (memory s) (RLoc v)) (query_choice queries (memory s) (RLoc v))
            (system_choice linear (memory s) (RLoc v)) x y z u v w)
          (guard_arguments E (kernel E) (evidence_names types x y z u v w) 1) j s
  | _, _, _, _, _, _, _ => undefined
  end.

Theorem normal_at_zero : forall E pick tables traversal choices queries linear normalize choose types e,
  normalization_api normalize ->
  at_zero (initialized_normal E pick tables traversal choices queries linear normalize choose types) e.
Proof.
  intros E pick tables traversal choices queries linear normalize choose types e Valid ds L a l p q k d P N n Q X S0 Gb Fb Ab Gc Fc Ac KQ KE.
  pose (h := argument_nodes N (RLoc k)).
  pose proof (all_normal_frames E pick tables traversal choices queries linear normalize Valid h) as Frames.
  pose proof (normal_case E pick tables traversal choices queries linear normalize Valid _ h Frames e
    (live_evidence_bound N (RLoc k) e Gc)) as Case.
  pose proof (Case ds L [] [] (RLoc a) l p (RLoc q) (RLoc k) (RLoc d) 0 P N n
    S0 Gb Fb Ab Gc Fc Ac ltac:(cbn; lia)) as Run.
  rewrite normal_source in Run.
  pose proof (wp_initializers E choose
    (normal_parameters E pick tables traversal
      (normal_checks E pick tables traversal choices queries linear normalize h)
      normalize (equality_tag (enc_evid e))
      (choice_for choices e) (query_for queries e) (system_for linear e) a (at_cell l) (at_cell p) q k d)
    (guard_arguments E (kernel E) (evidence_names types a (at_cell l) (at_cell p) q k d) 1)
    _ _ (State N n) ltac:(destruct (equality_tag (enc_evid e)); reflexivity)
    (proj1 S0) Run) as Init.
  assert (Ready : wp (initialized_normal E pick tables traversal choices queries linear normalize choose types
     (RLoc a) (RLoc (at_cell l)) (RLoc (at_cell p)) (RLoc q) (RLoc k) (RLoc d) (RVal (VInt (KI 32) 0)))
     (framed_post N n l p (locals_value []) (premises_value []) (checked_under ds L [] [] P e))
     (disturbed_post N n l p substitution_fails) (State N n)).
  { destruct Init as (o & (j & End) & Post). exists o. split; [|exact Post].
    exists j. intros u Le. cbn [initialized_normal memory].
    rewrite (live_equality N (RLoc k) e Gc), (live_choice choices N (RLoc k) e Gc), (live_query queries N (RLoc k) e Gc),
      (live_system linear N (RLoc k) e Gc). exact (End u Le). }
  eapply wp_mono; [exact Ready| |].
  - intros [M m] r [Hm [(gl & ga & EM) R]]. cbn [memory next] in *. subst M. auto.
  - intros [M m] x [Hm [(gl & vl & ga & va & EM) R]]. cbn [memory next] in *. subst M. auto.
Qed.
