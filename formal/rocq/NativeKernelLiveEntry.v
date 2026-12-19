(* Bind the public arguments in a selected order before entering the
   recursively scheduled validators, including those inside evidence. *)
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
  NativeKernelQueryFrame NativeKernelNestedQueries NativeKernelWalkInputs NativeKernelEvidenceBound.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope exec_scope.
Local Open Scope list_scope.


Definition nested_parameters (E : platform) (pick tables traversal choices queries : selection)
    (h : nat) (order active : option selection) (a b c d e f : place) : signature.
Proof.
  let child := constr:(nested_checks E pick tables traversal choices queries h) in
  let src := eval lazy beta iota zeta delta [nested_frame query_frame query_body branch_group] in
    (nested_frame E pick tables traversal child order active
      [RLoc a; RLoc b; RLoc c; RLoc d; RLoc e; RLoc f; RVal (VInt (KI 32) 0)]) in
  let ps := read_refs src in refine (Signature ps (seven _));
    intros x y z u v w i; guard_continuation src [x; y; z; u; v; w] i.
Defined.

(* Binding the source literal to the unsigned depth parameter
   produces the same entry as the recursive case at depth zero. *)
Lemma nested_source : forall E pick tables traversal choices queries h order active a b c d e f,
  nested_frame E pick tables traversal (nested_checks E pick tables traversal choices queries h)
    order active [RLoc a; RLoc b; RLoc c; RLoc d; RLoc e; RLoc f; RVal (VInt (KU 32) (Z.of_nat 0))] =
  source_bindings E (nested_parameters E pick tables traversal choices queries h order active a b c d e f).
Proof. reflexivity. Qed.

Definition initialized_nested E pick tables traversal choices queries choose types
    (a b c d e f g : rv) : exec rv :=
  match a, b, c, d, e, f, g with
  | RLoc x, RLoc y, RLoc z, RLoc u, RLoc v, RLoc w, RVal (VInt (KI 32) 0) =>
      fun j s =>
        let h := argument_nodes (memory s) (RLoc v) in
        initialize_guard E choose
          (nested_parameters E pick tables traversal choices queries h
            (branch_choice choices (memory s) (RLoc v)) (query_choice queries (memory s) (RLoc v))
            x y z u v w)
          (guard_arguments E (kernel E) (evidence_names types x y z u v w) 1) j s
  | _, _, _, _, _, _, _ => undefined
  end.

Lemma nested_at_zero : forall E pick tables traversal choices queries choose types e,
  at_zero (initialized_nested E pick tables traversal choices queries choose types) e.
Proof.
  intros E pick tables traversal choices queries choose types e ds L a l p q k d P N n Q X S0 Gb Fb Ab Gc Fc Ac KQ KE.
  pose (h := argument_nodes N (RLoc k)).
  pose proof (every_nested_frame type_of_ok normalizer describe_kind_holds describe_in_context_holds
    arithmetic_system_ok refutes_spec E pick tables traversal choices queries h) as Frames.
  pose proof (nested_case type_of_ok normalizer describe_kind_holds describe_in_context_holds
    arithmetic_system_ok refutes_spec E pick tables traversal choices queries _ h Frames e
    (live_evidence_bound N (RLoc k) e Gc)) as Case.
  pose proof (Case ds L [] [] (RLoc a) l p (RLoc q) (RLoc k) (RLoc d) 0 P N n
    S0 Gb Fb Ab Gc Fc Ac ltac:(cbn; lia)) as Run.
  rewrite nested_source in Run.
  pose proof (wp_initializers E choose
    (nested_parameters E pick tables traversal choices queries h (choice_for choices e) (query_for queries e) a (at_cell l) (at_cell p) q k d)
    (guard_arguments E (kernel E) (evidence_names types a (at_cell l) (at_cell p) q k d) 1)
    _ _ (State N n) eq_refl (proj1 S0) Run) as Init.
  assert (Ready : wp (initialized_nested E pick tables traversal choices queries choose types
     (RLoc a) (RLoc (at_cell l)) (RLoc (at_cell p)) (RLoc q) (RLoc k) (RLoc d) (RVal (VInt (KI 32) 0)))
     (framed_post N n l p (locals_value []) (premises_value []) (checked_under ds L [] [] P e))
     (disturbed_post N n l p substitution_fails) (State N n)).
  { destruct Init as (o & (j & End) & Post). exists o. split; [|exact Post].
    exists j. intros u Le. cbn [initialized_nested memory].
    rewrite (live_choice choices N (RLoc k) e Gc), (live_query queries N (RLoc k) e Gc). exact (End u Le). }
  eapply wp_mono; [exact Ready| |].
  - intros [M m] r [Hm [(gl & ga & EM) R]]. cbn [memory next] in *. subst M. auto.
  - intros [M m] x [Hm [(gl & vl & ga & va & EM) R]]. cbn [memory next] in *. subst M. auto.
Qed.
