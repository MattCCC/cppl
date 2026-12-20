From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing FloatFacts IntFacts NativeTypeAdmission NativeExecution NativeCxxSyntax
  NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic
  NativeKernelTypes NativeKernelInterface NativeKernelBoxes NativeKernelFactSteps NativeKernelIntFactTerms NativeKernelFloatFactTerms NativeKernelDepth NativeKernelFactorySupply NativeKernelFactoryLeaves
  NativeKernelPredicateSites NativeKernelFactoryTypeCalls.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
#[local] Unset Lia Cache.

(* Both arguments here are prvalues. Passing a named object can require copying. *)
Lemma term_literal_clock : forall E w s k v M j, below j M -> fits_width w -> fits_wide v ->
  wp (kernel E (term_header "Term::literal" 0) [RVal (V_int w s);RVal (VInt k v)])
    (fun t r => t = State M (S (S j)) /\ yields (enc_of_term (Lit w s v)) r)
    (fun _ _ => False) (State M j).
Proof.
  intros * B W V. numerals. enter.
  repeat first [lazymatch goal with |- wp (copy _ ?v) _ _ _ =>
      eapply (wp_now _ _ _ v); [intros; reflexivity|] end | step].
  split;reflexivity.
Qed.

Theorem boolean_literal_ticks : forall E z M j, below j M -> fits_wide z ->
  ends (kernel E (term_header "Term::literal" 0)
    [RVal (V_int 1 false);RVal (VInt (KI 32) z)]) (State M j)
    (Returned (State M (j+2)) (RVal (enc_of_term (Lit 1 false z)))).
Proof.
  intros * B V.
  destruct (term_literal_clock E 1 false
    (KI 32) z M j B ltac:(unfold fits_width;lia) V) as [o [End Post]].
  destruct o as [t r| | |];try contradiction. destruct Post as [-> Value].
  unfold yields in Value. subst r. replace (j+2) with (S (S j)) by lia. exact End.
Qed.
