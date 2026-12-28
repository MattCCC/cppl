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
  NativeKernelGuardBindingOrder NativeKernelInterleavedGuards NativeKernelCombinedBindings NativeKernelInitializedRoot NativeKernelInitializedValidator
  NativeKernelGuardEntry.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope exec_scope.
Local Open Scope list_scope.

#[local] Ltac fgo ::=
  repeat (repeat (lazymatch goal with
    | |- wp (?guard _ _ _ _ _ _ _) _ _ _ => tryif is_var guard then fail else fstep
    | |- wp (?validate _ _ _ _ _) _ _ _ => tryif is_var validate then fail else fstep
    | _ => fstep end); try (split_if; try (exfalso; congruence))).
#[local] Ltac lia ::=
  lazymatch goal with
  | |- ~ _ => first [assumption | apply not_eq_sym; assumption | idtac]
  | |- _ => idtac
  end;
  repeat match goal with X : forall _ _, _ -> ?K _ _ |- _ => clear X | X : ~ _ |- _ => clear X end; Zify.zify; xlia zchecker.
#[local] Unset Lia Cache.
#[local] Set Default Proof Using "All".

(* A validator may use a different evaluation order internally. At
   entry the premise buffer does not yet exist. On return the only
   mutable object is the empty buffer of locals. *)
Definition validation_at_zero (validator : rv -> rv -> rv -> rv -> rv -> exec rv) P :=
  forall ds L a l p d N n (Q : state -> rv -> Prop) (X : state -> exception_kind -> Prop),
  alone_state ds L [] (RLoc a) (RLoc d) l N n ->
  gives N (RLoc p) (enc_prop P) -> fits_prop P -> away (RLoc p) l l ->
  (forall gl m r, n <= m -> validated ds [] P r ->
     Q (State (update l (Cell gl (locals_value [])) N) m) r) ->
  (forall gl vl m x, n <= m -> only_allocation x ->
     X (State (update l (Cell gl vl) N) m) x) ->
  wp (validator (RLoc a) (RLoc (at_cell l)) (RLoc p) (RLoc d) (RVal (VInt (KI 32) 0))) Q X (State N n).

(* The guard over the arguments calls neither function that is replaced. *)
Lemma both_guards_beside : forall refuse validator guard, kernel_beside refuse (both_guards refuse validator guard).
Proof.
  intros refuse validator guard i args K. unfold beside_checks in K. apply negb_true_iff, orb_false_elim in K as [Under Validate].
  unfold both_guards. rewrite Validate. unfold with_guard. rewrite Under. reflexivity.
Qed.

Section Public.
Hypothesis type_of_ok : type_of_refines.
Hypothesis describe_kind_ok : describe_kind_refines.
Let validate_ok := validate_alone type_of_ok describe_kind_ok.

Ltac public_state :=
  unfold alone_state, proof_state; repeat match goal with |- _ /\ _ => split end;
  first [ below_tac | (split; [assumption | eexists; gives_tac]) | (split; [assumption | gives_tac]) | lia | assumption
        | (eexists; lookup_tac) | away_tac | exact I | (cbn [List.length]; unfold fits_size; numerals; lia) ].

Ltac forget_unused :=
  repeat match goal with K : state -> control -> Prop, HK : forall t c, _ -> ?K t c |- _ =>
    lazymatch goal with |- context [K] => fail | _ => idtac end; clear HK K end.

Lemma checked_entry : forall validator call_guard refuse a b c d ds revision P e L M n,
  validation_at_zero validator P -> at_zero call_guard e ->
  below n M -> context_fits ds -> fits_prop P -> fits_evid e -> limits_fit L ->
  argument_is (State M n) (enc_context ds revision) a -> argument_is (State M n) (enc_prop P) b ->
  argument_is (State M n) (enc_evid e) c -> argument_is (State M n) (enc_limits L) d ->
  pure (kernel_body refuse (both_guards refuse validator call_guard) entry_point [a; b; c; d]) M n (replayable ds revision L P e) only_allocation.
Proof using.
  intros validator call_guard refuse a b c d ds revision P e L M n Validate Cases B Fds FP Fe FL Ga Gb Gc Gd. rewrite check_body_binds.
  eapply pure_argument; [exact B | exact Ga | reflexivity | right; reflexivity |]. intros M0 p0 n0 B0 L0 X0 F0.
  eapply pure_argument; [exact B0 | eapply argument_later; [exact Gb | extends_tac] | reflexivity | right; reflexivity |]. intros M1 p1 n1 B1 L1 X1 F1.
  eapply pure_argument; [exact B1 | eapply argument_later; [exact Gc | extends_tac] | reflexivity | right; reflexivity |]. intros M2 p2 n2 B2 L2 X2 F2.
  eapply pure_argument; [exact B2 | eapply argument_later; [exact Gd | extends_tac] | reflexivity | right; reflexivity |]. intros M3 p3 n3 B3 L3 X3 F3.
  clear Ga Gb Gc Gd. unfold pure.
  eapply (check_enters_whole refuse (both_guards refuse validator call_guard) (both_guards_beside refuse validator call_guard) p0 p1 p2 p3 P e L M3 n3);
    [exact B3 | exact FP | exact Fe | exact FL | fetch_tac | fetch_tac | exact F3 | | |].
  1: intros m x Lm Ox; split; [reflexivity | split; [exact Lm | exact Ox]].
  1: intros m Lm; split; [reflexivity | split; [exact Lm | right; eexists; reflexivity]].
  intros w [Lw _] Dmax. pose proof (below_later _ _ _ B3 (Nat.lt_le_incl _ _ Lw)) as Bw. run_statements. fgo.
  pose proof (fetch_root _ _ _ _ F0 B0) as R0. pose proof (fetch_root _ _ _ _ F1 B1) as R1.
  pose proof (fetch_root _ _ _ _ F2 B2) as R2. pose proof (fetch_root _ _ _ _ F3 B3) as R3.
  eapply (Validate ds L p0 w p1 p3); [public_state | gives_tac | exact FP | away_tac | |].
  2: { intros gl vl m x Lm Ax. cbn [update]; rewrite ?Nat.eqb_refl. destruct x; try discriminate Ax; fgo. }
  intros gl m r Lm V. cbn [update]; rewrite ?Nat.eqb_refl. destruct V as [[[v0 ->] (Q & EQ & VQ)] | (v & -> & (k & text & _ & ->))].
  2: { fgo; try solve [uncaught_storage; leave; reflexivity]. leave. right. eexists. reflexivity. }
  apply encoded_prop in EQ. subst P. fgo.
  eapply (Cases ds L p0 w (S m) p1 p2 p3 Q);
    [public_state | fetch_tac | apply prop_fits_iff; exact FP | away_tac | fetch_tac | exact Fe | away_tac | |].
  2: { intros gl' vl ga va m' x Lm' Hx. cbn [update]; rewrite ?Nat.eqb_refl, update_cons by lia; cbn [update]; rewrite ?Nat.eqb_refl.
       destruct Hx as [Hx|Hx]; [destruct x; try discriminate Hx | subst x]; forget_unused; fgo.
       all: try solve [uncaught_storage; leave; reflexivity].
       all: leave; first [reflexivity | right; eexists; reflexivity]. }
  intros gl' ga m' r Lm' V. cbn [update]; rewrite ?Nat.eqb_refl, update_cons by lia; cbn [update]; rewrite ?Nat.eqb_refl.
  destruct V as [[[w' ->] (k & Ek & Ck)] | (v & -> & (k & text & _ & ->))].
  2: { fgo; try solve [uncaught_storage; leave; reflexivity]. leave. right. eexists. reflexivity. }
  fgo; try solve [uncaught_storage; leave; reflexivity].
  eapply wp_mono; [eapply (acceptance_prepared _ _ _ _ (native_of_prop Q)); [below_tac | | exact F0]; extends_tac | |].
  2: { intros [M' m''] x [EM [Lm2 Hx]]. cbn [memory next] in EM, Lm2. subst M'. destruct x; try discriminate Hx; fgo. }
  intros [M' m''] r [EM [Lm2 Hr]]. cbn [memory next] in EM, Lm2. subst M'. rewrite Hr. fgo; try solve [uncaught_storage; leave; reflexivity]. leave. left.
  exists (VObj C_Acceptance [(F_proposition_, enc_of_prop Q); (F_revision, VShared revision); (F_valid, VBool true)]), Q, k.
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  exact (conj Ek (conj VQ (conj Ck Dmax))).
Qed.

Lemma validation_from_order : forall refuse validator P,
  validation_order refuse validator -> validation_at_zero validator P.
Proof using type_of_ok describe_kind_ok.
  intros refuse validator P Validate ds L a l p d N n Q X S0 G F A KQ KX.
  apply Validate; [exact (proj1 S0)|].
  apply (wp_alike _ _ _ _ _ _ _ (validator_depth_literal refuse _ _ _ _)).
  exact (call_alone refuse (S (native_prop_size P)) (fun U _ => validate_ok refuse U)
    ds L [] (RLoc a) l (RLoc p) (RLoc d) 0 P N n Q X (Nat.lt_succ_diag_r _) S0 G F A ltac:(cbn; lia) KQ KX).
Qed.

Lemma combined_entry_replayable : forall validator call_guard refuse a b c d ds revision P e L M n,
  validation_order refuse validator -> at_zero call_guard e ->
  below n M -> context_fits ds -> fits_prop P -> fits_evid e -> limits_fit L ->
  argument_is (State M n) (enc_context ds revision) a -> argument_is (State M n) (enc_prop P) b ->
  argument_is (State M n) (enc_evid e) c -> argument_is (State M n) (enc_limits L) d ->
  pure (kernel_body refuse (both_guards refuse validator call_guard) entry_point [a; b; c; d]) M n (replayable ds revision L P e) only_allocation.
Proof using type_of_ok describe_kind_ok.
  intros validator call_guard refuse a b c d ds revision P e L M n Validate.
  apply checked_entry. exact (validation_from_order refuse validator P Validate).
Qed.
End Public.
