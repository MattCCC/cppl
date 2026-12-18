(* The argument and binding order at the public guards can be
   selected independently of the pairs and triples in their bodies. *)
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
  NativeKernelInitializedValidator NativeKernelCombinedEntry NativeKernelBranchOrder NativeKernelBranchEvidence.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope exec_scope.
Local Open Scope list_scope.


Definition branch_parameters (E : platform) (pick tables traversal choices : selection)
    (h : nat) (order : option selection) (a b c d e f : place) : signature.
Proof.
  let child := constr:(branch_frames E pick tables traversal choices h) in
  let src := eval lazy beta iota zeta delta [chosen_frame branch_frame branch_body branch_group] in
    (chosen_frame E pick tables traversal child order
      [RLoc a; RLoc b; RLoc c; RLoc d; RLoc e; RLoc f; RVal (VInt (KI 32) 0)]) in
  let ps := read_refs src in refine (Signature ps (seven _));
    intros x y z u v w i; guard_continuation src [x; y; z; u; v; w] i.
Defined.

(* Binding the source literal to the unsigned depth parameter
   produces the same entry as the recursive case at depth zero. *)
Lemma branch_source : forall E pick tables traversal choices h order a b c d e f,
  chosen_frame E pick tables traversal (branch_frames E pick tables traversal choices h)
    order [RLoc a; RLoc b; RLoc c; RLoc d; RLoc e; RLoc f; RVal (VInt (KU 32) (Z.of_nat 0))] =
  source_bindings E (branch_parameters E pick tables traversal choices h order a b c d e f).
Proof. reflexivity. Qed.

Definition initialized_branch E pick tables traversal choices h choose types
    (a b c d e f g : rv) : exec rv :=
  match a, b, c, d, e, f, g with
  | RLoc x, RLoc y, RLoc z, RLoc u, RLoc v, RLoc w, RVal (VInt (KI 32) 0) =>
      fun j s =>
        initialize_guard E choose
          (branch_parameters E pick tables traversal choices h
            (branch_choice choices (memory s) (RLoc v)) x y z u v w)
          (guard_arguments E (kernel E) (evidence_names types x y z u v w) 1) j s
  | _, _, _, _, _, _, _ => undefined
  end.

Lemma branch_at_zero : forall E pick tables traversal choices h choose types e,
  frame_case (chosen_frame E pick tables traversal (branch_frames E pick tables traversal choices h)
    (choice_for choices e)) e ->
  at_zero (initialized_branch E pick tables traversal choices h choose types) e.
Proof.
  intros E pick tables traversal choices h choose types e Case ds L a l p q k d P N n Q X S0 Gb Fb Ab Gc Fc Ac KQ KE.
  pose proof (Case ds L [] [] (RLoc a) l p (RLoc q) (RLoc k) (RLoc d) 0 P N n
    S0 Gb Fb Ab Gc Fc Ac ltac:(cbn; lia)) as Run.
  rewrite branch_source in Run.
  pose proof (wp_initializers E choose
    (branch_parameters E pick tables traversal choices h (choice_for choices e) a (at_cell l) (at_cell p) q k d)
    (guard_arguments E (kernel E) (evidence_names types a (at_cell l) (at_cell p) q k d) 1)
    _ _ (State N n) eq_refl (proj1 S0) Run) as Init.
  assert (Ready : wp (initialized_branch E pick tables traversal choices h choose types
     (RLoc a) (RLoc (at_cell l)) (RLoc (at_cell p)) (RLoc q) (RLoc k) (RLoc d) (RVal (VInt (KI 32) 0)))
     (framed_post N n l p (locals_value []) (premises_value []) (checked_under ds L [] [] P e))
     (disturbed_post N n l p substitution_fails) (State N n)).
  { destruct Init as (o & (j & End) & Post). exists o. split; [|exact Post].
    exists j. intros u Le. cbn [initialized_branch memory].
    rewrite (live_choice choices N (RLoc k) e Gc). exact (End u Le). }
  eapply wp_mono; [exact Ready| |].
  - intros [M m] r [Hm [(gl & ga & EM) R]]. cbn [memory next] in *. subst M. auto.
  - intros [M m] x [Hm [(gl & vl & ga & va & EM) R]]. cbn [memory next] in *. subst M. auto.
Qed.
