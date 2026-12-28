(* The public check of check.cpp: it returns an Acceptance only for the
   proposition it was given, after validate_proposition and check_under passed
   on it with nothing assumed, and then the model's checker accepts the same
   proposition on the same evidence. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Checker Certificate Linear Normalize CheckedSubstitution KernelFuel EvidenceReplay
  NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics
  NativeCxxLogic NativeCxxFrames NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues
  NativeKernelTrees NativeKernelLogic NativeKernelTypes NativeKernelBoxes NativeKernelInterface NativeKernelSubstitution
  NativeKernelTerms NativeKernelDescriptions NativeKernelPropositions
  NativeKernelEvidence NativeTypeAdmission NativeKernelChecker NativeKernelSizes NativeKernelUnder NativeKernelValidation
  NativeKernelRefutes NativeKernelContextAgreement KernelEntry NativeObligations NativeKernelSoundness NativeKernelGuardEntry.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope exec_scope.
Local Open Scope list_scope.

(* The model's context of the definitions looks them up as the kernel does. *)
Lemma replayed : forall ds d, replay_lookup (rows_of ds) d =
  option_map (fun x => ReplayDefinition (def_id x) (def_parameters x) (def_result x) (def_body x)) (definition_of ds d).
Proof.
  intros ds d. unfold definition_of. induction ds as [|x ds IH]; [reflexivity|].
  cbn [rows_of map replay_lookup find]. rewrite (Nat.eqb_sym d). destruct (Nat.eqb (def_id x) d); [reflexivity | exact IH].
Qed.
Lemma signature_replayed : forall ds d, replay_sig (rows_of ds) d = signature_of ds d.
Proof. intros. unfold replay_sig, signature_of. rewrite replayed. destruct (definition_of ds d); reflexivity. Qed.
Lemma body_replayed : forall ds d, replay_body (rows_of ds) d = body_of ds d.
Proof. intros. unfold replay_body, body_of. rewrite replayed. destruct (definition_of ds d); reflexivity. Qed.

(* Evidence the checker's model accepts with nothing assumed is evidence the
   model of the whole kernel accepts, in every context of the definitions. *)
Lemma checked_in_context : forall ds L Q k, valid (signature_of ds) [] Q = true -> checks ds L [] [] Q k ->
  forall C, context_of ds C -> exists l, forall l', l <= l' ->
    kernel_check_at_normal C (S (max_term_depth L)) l' check_certificate Q k = true.
Proof.
  intros ds L Q k V [l K] C [Sig Body]. exists l. intros l' Hl. specialize (K l' Hl).
  assert (Es : forall d, signature_of ds d = c_sig C d) by (intros; rewrite Sig; symmetry; apply signature_replayed).
  assert (Eb : forall d, body_of ds d = c_body C d) by (intros; rewrite Body; symmetry; apply body_replayed).
  unfold kernel_check_at_normal, kernel_check_with_fuels, check.
  rewrite <- (valid_agrees _ _ Es), V. cbn [andb].
  rewrite <- K. symmetry. apply chk_agrees; [exact Es | |].
  - intros t. unfold normal_of. apply norm_agrees; assumption.
  - intros G Fs P c. unfold linear_at, lin_ok_at_normal. rewrite (system_agrees _ _ _ _ Es Eb). reflexivity.
Qed.

(* The two writings of the model's evidence as native objects. *)
Lemma evidence_entry : forall k, NativeKernelEvidence.native_of_evid k = KernelEntry.native_of_evid k.
Proof. reflexivity. Qed.

(* An argument of the public check, bound to the parameter that names it. *)
Lemma pure_argument : forall A refuse layout t r v (k : place -> exec A) M n P X,
  below n M -> argument_is (State M n) v r -> initialize refuse layout t v = ret v ->
  (t = RAny \/ has_type t v = true) ->
  (forall M' p n', below n' M' -> n <= n' -> extends M M' -> fetch M' p = Some v -> pure (k p) M' n' P X) ->
  pure (bind_reference refuse layout t r k) M n P X.
Proof.
  intros A refuse layout t r v k M n P X B G I T K.
  assert (Place : forall p, argument_is (State M n) v (RLoc p) -> fetch M p = Some v).
  { intros p Ap. specialize (Ap 0). cbn [read] in Ap. unfold load in Ap. cbn [memory] in Ap.
    destruct (fetch M p) as [[]|]; try discriminate; injection Ap as <-; reflexivity. }
  destruct r as [w|p|p].
  - specialize (G 0). cbn in G. injection G as ->. eapply (pure_bind_reference A refuse layout t (RVal v) v); eauto. reflexivity.
  - eapply (pure_bind_reference A refuse layout t (RLoc p) v); eauto. exact (Place p G).
  - change (pure (bind_reference refuse layout t (RLoc p) k) M n P X).
    eapply (pure_bind_reference A refuse layout t (RLoc p) v); eauto. exact (Place p G).
Qed.
Lemma argument_later : forall M n M' n' v r, argument_is (State M n) v r -> extends M M' -> argument_is (State M' n') v r.
Proof.
  intros M n M' n' v r A X d. specialize (A d). destruct r as [w|p|p]; cbn [read] in *; [injection A as ->; reflexivity | |];
    unfold load in *; cbn [memory] in *; destruct (fetch M p) as [u|] eqn:F; try discriminate;
    rewrite (fetch_extends M M' p u F X); destruct u; try discriminate; injection A as <-; reflexivity.
Qed.
#[local] Ltac lia ::=
  lazymatch goal with
  | |- ~ _ => first [assumption | apply not_eq_sym; assumption | idtac]
  | |- _ => idtac
  end;
  repeat match goal with X : forall _ _, _ -> ?K _ _ |- _ => clear X | X : ~ _ |- _ => clear X end; Zify.zify; xlia zchecker.
#[local] Unset Lia Cache.
#[local] Set Default Proof Using "All".

(* Nothing is assumed to begin with: the two buffers hold nothing. *)
Section Public.
Hypothesis type_of_ok : type_of_refines.
Hypothesis describe_kind_ok : describe_kind_refines.
Hypothesis check_under_ok : forall refuse, check_under_at refuse.
Let validate_ok := validate_alone type_of_ok describe_kind_ok.

(* The depth both judgements start at is a literal, which the parameter converts. *)
Lemma validate_from_zero : forall refuse a b c d, alike refuse (check_function "validate_proposition" 0)
  [RLoc a; RLoc b; RLoc c; RLoc d; RVal (VInt (KI 32) 0)] [RLoc a; RLoc b; RLoc c; RLoc d; RVal (VInt (KU 32) (Z.of_nat 0))].
Proof. literal_arguments. Qed.
Lemma under_from_zero : forall refuse a b c d e f, alike refuse (check_function "check_under" 0)
  [RLoc a; RLoc b; RLoc c; RLoc d; RLoc e; RLoc f; RVal (VInt (KI 32) 0)]
  [RLoc a; RLoc b; RLoc c; RLoc d; RLoc e; RLoc f; RVal (VInt (KU 32) (Z.of_nat 0))].
Proof. literal_arguments. Qed.
Ltac public_state :=
  unfold alone_state, proof_state; repeat match goal with |- _ /\ _ => split end;
  first [ below_tac | (split; [assumption | eexists; gives_tac]) | (split; [assumption | gives_tac]) | lia | assumption
        | (eexists; lookup_tac) | away_tac | exact I | (cbn [List.length]; unfold fits_size; numerals; lia) ].

(* The Acceptance of a proposition under the revision of the definitions. *)
Lemma acceptance_made : forall refuse p q ds revision Q M0 M1 M n, below n M -> extends M0 M -> extends M1 M ->
  fetch M0 p = Some (enc_context ds revision) -> fetch M1 q = Some (enc_prop Q) -> fits_prop Q ->
  pure (kernel refuse (acceptance_function "Acceptance::constructor" 1) [RLoc p; RLoc q]) M n
    (yields (VObj C_Acceptance [(F_proposition_, enc_prop Q); (F_revision, VShared revision); (F_valid, VBool true)])) only_allocation.
Proof.
  intros refuse p q ds revision Q M0 M1 M n B X0 X1 F0 F1 FQ. enter. fgo. leave. reflexivity.
Qed.

(* The proposition has already been copied by its argument unit. *)
Lemma acceptance_prepared : forall refuse p ds revision Q M0 M n, below n M -> extends M0 M ->
  fetch M0 p = Some (enc_context ds revision) ->
  pure (kernel refuse (acceptance_function "Acceptance::constructor" 1) [RLoc p; RVal (enc_prop Q)]) M n
    (yields (VObj C_Acceptance [(F_proposition_, enc_prop Q); (F_revision, VShared revision); (F_valid, VBool true)])) only_allocation.
Proof using.
  intros refuse p ds revision Q M0 M n B X0 F0. enter. fgo. leave. reflexivity.
Qed.

(* An exception leaves the continuations of the block behind. *)
Ltac forget_unused :=
  repeat match goal with K : state -> control -> Prop, HK : forall t c, _ -> ?K t c |- _ =>
    lazymatch goal with |- context [K] => fail | _ => idtac end; clear HK K end.

(* Keep the validation result, depth guard and exact checked evidence
   available to proofs of the storage used by both passes. *)
Definition replayable ds revision L P e (r : rv) : Prop :=
  (exists v Q k, r = RVal (VExp (RClass C_Acceptance) (RClass C_Rejection) true v) /\
     accepted Q revision v /\ P = native_of_prop Q /\
     evid_of_native e = Some k /\ valid (signature_of ds) [] Q = true /\
     checks ds L [] [] Q k /\ (Z.of_nat (max_term_depth L) < 4294967295)%Z) \/
  (exists v, r = RVal (VExp (RClass C_Acceptance) (RClass C_Rejection) false v)).

Lemma check_replayable : forall refuse a b c d ds revision P e L M n,
  below n M -> context_fits ds -> fits_prop P -> fits_evid e -> limits_fit L ->
  argument_is (State M n) (enc_context ds revision) a -> argument_is (State M n) (enc_prop P) b ->
  argument_is (State M n) (enc_evid e) c -> argument_is (State M n) (enc_limits L) d ->
  pure (kernel refuse entry_point [a; b; c; d]) M n (replayable ds revision L P e) only_allocation.
Proof.
  intros refuse a b c d ds revision P e L M n B Fds FP Fe FL Ga Gb Gc Gd. apply pure_enter. rewrite check_body_binds.
  eapply pure_argument; [exact B | exact Ga | reflexivity | right; reflexivity |]. intros M0 p0 n0 B0 L0 X0 F0.
  eapply pure_argument; [exact B0 | eapply argument_later; [exact Gb | extends_tac] | reflexivity | right; reflexivity |]. intros M1 p1 n1 B1 L1 X1 F1.
  eapply pure_argument; [exact B1 | eapply argument_later; [exact Gc | extends_tac] | reflexivity | right; reflexivity |]. intros M2 p2 n2 B2 L2 X2 F2.
  eapply pure_argument; [exact B2 | eapply argument_later; [exact Gd | extends_tac] | reflexivity | right; reflexivity |]. intros M3 p3 n3 B3 L3 X3 F3.
  clear Ga Gb Gc Gd. unfold pure.
  eapply (check_enters_whole refuse (kernel refuse) (kernel_beside_itself refuse) p0 p1 p2 p3 P e L M3 n3);
    [exact B3 | exact FP | exact Fe | exact FL | fetch_tac | fetch_tac | exact F3 | | |].
  1: intros m x Lm Ox; split; [reflexivity | split; [exact Lm | exact Ox]].
  1: intros m Lm; split; [reflexivity | split; [exact Lm | right; eexists; reflexivity]].
  (* The guard lets whole objects through, and the cell of the locals is the
     one at which its block ended. *)
  intros w [Lw _] Dmax. pose proof (below_later _ _ _ B3 (Nat.lt_le_incl _ _ Lw)) as Bw. run_statements. fgo.
  pose proof (fetch_root _ _ _ _ F0 B0) as R0. pose proof (fetch_root _ _ _ _ F1 B1) as R1.
  pose proof (fetch_root _ _ _ _ F2 B2) as R2. pose proof (fetch_root _ _ _ _ F3 B3) as R3.
  apply (wp_alike _ _ _ _ _ _ _ (validate_from_zero refuse _ _ _ _)).
  eapply (call_alone refuse (S (native_prop_size P)) (fun Q _ => validate_ok refuse Q) ds L [] (RLoc p0) w (RLoc p1) (RLoc p3) 0 P);
    [lia | public_state | gives_tac | exact FP | away_tac | lia | |].
  2: { intros gl vl m x Lm Ax. cbn [update]; rewrite ?Nat.eqb_refl. destruct x; try discriminate Ax; fgo. }
  intros gl m r Lm V. cbn [update]; rewrite ?Nat.eqb_refl. destruct V as [[[v0 ->] (Q & EQ & VQ)] | (v & -> & (k & text & _ & ->))].
  2: { fgo; try solve [uncaught_storage; leave; reflexivity]. leave. right. eexists. reflexivity. }
  apply encoded_prop in EQ. subst P. fgo.
  apply (wp_alike _ _ _ _ _ _ _ (under_from_zero refuse _ _ _ _ _ _)).
  eapply (call_under refuse (check_under_ok refuse) ds L [] [] (RLoc p0) w (S m) (RLoc p1) (RLoc p2) (RLoc p3) 0 Q e);
    [public_state | gives_tac | apply prop_fits_iff; exact FP | away_tac | gives_tac | exact Fe | away_tac | lia | |].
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

Lemma check_decides : forall refuse a b c d ds revision P e L M n,
  below n M -> context_fits ds -> fits_prop P -> fits_evid e -> limits_fit L ->
  argument_is (State M n) (enc_context ds revision) a -> argument_is (State M n) (enc_prop P) b ->
  argument_is (State M n) (enc_evid e) c -> argument_is (State M n) (enc_limits L) d ->
  pure (kernel refuse entry_point [a; b; c; d]) M n (decided ds revision L P e) only_allocation.
Proof.
  intros refuse a b c d ds revision P e L M n B Fds FP Fe FL Ga Gb Gc Gd.
  eapply pure_weaken; [exact (check_replayable refuse a b c d ds revision P e L M n
    B Fds FP Fe FL Ga Gb Gc Gd)| |auto].
  intros r [(v & Q & k & R & A & Goal & Ek & VQ & Ck & _)|Reject]; [|now right].
  left. exists v, Q, k. split; [exact R|]. split; [exact A|]. split; [exact Goal|].
  split; [rewrite <- evidence_entry; symmetry; apply encoded_evid; exact Ek | exact (checked_in_context ds L Q k VQ Ck)].
Qed.
End Public.
