(* Execute check.cpp from argument binding through publication.
   The same proof applies to a single selected evidence frame and to
   recursively selected frames. The literal zero is bound by the guard. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Checker Certificate Linear Normalize CheckedSubstitution KernelFuel EvidenceReplay
  NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics
  NativeCxxLogic NativeCxxFrames NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues
  NativeKernelTrees NativeKernelLogic NativeKernelTypes NativeKernelBoxes NativeKernelInterface NativeKernelSubstitution
  NativeKernelTerms NativeKernelDescriptions NativeKernelPropositions
  NativeKernelEvidence NativeTypeAdmission NativeKernelChecker NativeKernelSizes NativeKernelUnder NativeKernelValidation
  NativeKernelRefutes NativeKernelContextAgreement KernelEntry NativeObligations NativeKernelSoundness
  NativeCxxPlatform NativeCxxOperandSelection NativeKernelGuardSelection NativeKernelGuardProducts
  NativeKernelGuardEntry NativeKernelAcceptance NativeKernelSelectedGuard.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope exec_scope.
Local Open Scope list_scope.

#[local] Ltac fgo ::=
  repeat (repeat (lazymatch goal with
    | |- wp (?guard _ _ _ _ _ _ _) _ _ _ => tryif is_var guard then fail else fstep
    | _ => fstep end); try (split_if; try (exfalso; congruence))).
#[local] Ltac lia ::=
  lazymatch goal with
  | |- ~ _ => first [assumption | apply not_eq_sym; assumption | idtac]
  | |- _ => idtac
  end;
  repeat match goal with X : forall _ _, _ -> ?K _ _ |- _ => clear X | X : ~ _ |- _ => clear X end; Zify.zify; xlia zchecker.
#[local] Unset Lia Cache.
#[local] Set Default Proof Using "All".

(* These two operations have no dependency on the recursion of the
   evidence checker. Keep them out of the induction hypotheses. *)
Lemma validator_depth_literal : forall refuse a b c d, alike refuse (check_function "validate_proposition" 0)
  [RLoc a; RLoc b; RLoc c; RLoc d; RVal (VInt (KI 32) 0)] [RLoc a; RLoc b; RLoc c; RLoc d; RVal (VInt (KU 32) (Z.of_nat 0))].
Proof. literal_arguments. Qed.

(* The guard over the arguments calls neither function that is replaced. *)
Lemma with_guard_beside : forall refuse guard, kernel_beside refuse (with_guard refuse guard).
Proof.
  intros refuse guard i args K. unfold beside_checks in K. apply negb_true_iff, orb_false_elim in K as [K _].
  unfold with_guard. rewrite K. reflexivity.
Qed.

Lemma ordered_constructor : forall refuse p q ds revision Q M0 M1 M n, below n M -> extends M0 M -> extends M1 M ->
  fetch M0 p = Some (enc_context ds revision) -> fetch M1 q = Some (enc_prop Q) -> fits_prop Q ->
  pure (kernel refuse (acceptance_function "Acceptance::constructor" 1) [RLoc p; RLoc q]) M n
    (yields (VObj C_Acceptance [(F_proposition_, enc_prop Q); (F_revision, VShared revision); (F_valid, VBool true)])) only_allocation.
Proof.
  intros refuse p q ds revision Q M0 M1 M n B X0 X1 F0 F1 FQ. enter. fgo. leave. reflexivity.
Qed.

Section Public.
Hypothesis type_of_ok : type_of_refines.
Hypothesis describe_kind_ok : describe_kind_refines.
Hypothesis check_under_ok : forall refuse, check_under_at refuse.
Let validate_ok := validate_alone type_of_ok describe_kind_ok.

Ltac public_state :=
  unfold alone_state, proof_state; repeat match goal with |- _ /\ _ => split end;
  first [ below_tac | (split; [assumption | eexists; gives_tac]) | (split; [assumption | gives_tac]) | lia | assumption
        | (eexists; lookup_tac) | away_tac | exact I | (cbn [List.length]; unfold fits_size; numerals; lia) ].

Ltac forget_unused :=
  repeat match goal with K : state -> control -> Prop, HK : forall t c, _ -> ?K t c |- _ =>
    lazymatch goal with |- context [K] => fail | _ => idtac end; clear HK K end.

Definition at_zero (call_guard : rv -> rv -> rv -> rv -> rv -> rv -> rv -> exec rv) (e : native_evid) :=
  forall ds L a l h q k d P N n (Q : state -> rv -> Prop) (X : state -> exception_kind -> Prop),
  proof_state ds L [] [] (RLoc a) (RLoc d) l h N n ->
  fetch N q = Some (enc_of_prop P) -> prop_fits P -> away (RLoc q) l h ->
  fetch N k = Some (enc_evid e) -> fits_evid e -> away (RLoc k) l h ->
  (forall gl ga m r, n <= m -> checked_under ds L [] [] P e r ->
     Q (State (update l (Cell gl (locals_value [])) (update h (Cell ga (premises_value [])) N)) m) r) ->
  (forall gl vl ga va m x, n <= m -> substitution_fails x ->
     X (State (update l (Cell gl vl) (update h (Cell ga va) N)) m) x) ->
  wp (call_guard (RLoc a) (RLoc (at_cell l)) (RLoc (at_cell h)) (RLoc q) (RLoc k) (RLoc d)
        (RVal (VInt (KI 32) 0))) Q X (State N n).

Lemma entry_replayable : forall call_guard refuse a b c d ds revision P e L M n,
  at_zero call_guard e ->
  below n M -> context_fits ds -> fits_prop P -> fits_evid e -> limits_fit L ->
  argument_is (State M n) (enc_context ds revision) a -> argument_is (State M n) (enc_prop P) b ->
  argument_is (State M n) (enc_evid e) c -> argument_is (State M n) (enc_limits L) d ->
  pure (kernel_body refuse (with_guard refuse call_guard) entry_point [a; b; c; d]) M n (replayable ds revision L P e) only_allocation.
Proof using type_of_ok describe_kind_ok.
  intros call_guard refuse a b c d ds revision P e L M n Cases B Fds FP Fe FL Ga Gb Gc Gd. rewrite check_body_binds.
  eapply pure_argument; [exact B | exact Ga | reflexivity | right; reflexivity |]. intros M0 p0 n0 B0 L0 X0 F0.
  eapply pure_argument; [exact B0 | eapply argument_later; [exact Gb | extends_tac] | reflexivity | right; reflexivity |]. intros M1 p1 n1 B1 L1 X1 F1.
  eapply pure_argument; [exact B1 | eapply argument_later; [exact Gc | extends_tac] | reflexivity | right; reflexivity |]. intros M2 p2 n2 B2 L2 X2 F2.
  eapply pure_argument; [exact B2 | eapply argument_later; [exact Gd | extends_tac] | reflexivity | right; reflexivity |]. intros M3 p3 n3 B3 L3 X3 F3.
  clear Ga Gb Gc Gd. unfold pure.
  eapply (check_enters_whole refuse (with_guard refuse call_guard) (with_guard_beside refuse call_guard) p0 p1 p2 p3 P e L M3 n3);
    [exact B3 | exact FP | exact Fe | exact FL | fetch_tac | fetch_tac | exact F3 | | |].
  1: intros m x Lm Ox; split; [reflexivity | split; [exact Lm | exact Ox]].
  1: intros m Lm; split; [reflexivity | split; [exact Lm | right; eexists; reflexivity]].
  intros w [Lw _] Dmax. pose proof (below_later _ _ _ B3 (Nat.lt_le_incl _ _ Lw)) as Bw. run_statements. fgo.
  pose proof (fetch_root _ _ _ _ F0 B0) as R0. pose proof (fetch_root _ _ _ _ F1 B1) as R1.
  pose proof (fetch_root _ _ _ _ F2 B2) as R2. pose proof (fetch_root _ _ _ _ F3 B3) as R3.
  apply (wp_alike _ _ _ _ _ _ _ (validator_depth_literal refuse _ _ _ _)).
  eapply (call_alone refuse (S (native_prop_size P)) (fun Q _ => validate_ok refuse Q) ds L [] (RLoc p0) w (RLoc p1) (RLoc p3) 0 P);
    [lia | public_state | gives_tac | exact FP | away_tac | lia | |].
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

Lemma ordered_replayable : forall pick refuse a b c d ds revision P e L M n,
  guard_case pick refuse e ->
  below n M -> context_fits ds -> fits_prop P -> fits_evid e -> limits_fit L ->
  argument_is (State M n) (enc_context ds revision) a -> argument_is (State M n) (enc_prop P) b ->
  argument_is (State M n) (enc_evid e) c -> argument_is (State M n) (enc_limits L) d ->
  pure (selected_entry pick refuse [a; b; c; d]) M n (replayable ds revision L P e) only_allocation.
Proof.
  intros pick refuse a b c d ds revision P e L M n Cases.
  exact (entry_replayable (reordered_guard pick refuse) refuse a b c d ds revision P e L M n
    (invoke_guard pick refuse e Cases)).
Qed.
End Public.
