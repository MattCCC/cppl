(* Extract the calls gating an Acceptance from check.cpp itself.
   The parameter locations and both stack cells are those used by the
   captured body, including a reference into a caller subobject. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Checker Certificate Linear Normalize CheckedSubstitution KernelFuel EvidenceReplay
  NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics
  NativeCxxLogic NativeCxxFrames NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues
  NativeKernelTrees NativeKernelLogic NativeKernelTypes NativeKernelBoxes NativeKernelInterface NativeKernelSubstitution
  NativeKernelTerms NativeKernelDescriptions NativeKernelPropositions
  NativeKernelEvidence NativeTypeAdmission NativeKernelChecker NativeKernelSizes NativeKernelUnder NativeKernelValidation
  NativeKernelRefutes NativeKernelContextAgreement KernelEntry NativeObligations NativeKernelSoundness
  NativeCxxPlatform NativeKernelGuardEntry NativeKernelAcceptance NativeKernelPublicBindings NativeCxxOperands NativeCxxOrder.
From CppL Require NativeCxxUnitRules.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope exec_scope.
Local Open Scope list_scope.

Definition parameters M n a b c d ds rev P e L N l ctx goal proof limits :=
  exists M0 n0 M1 n1 M2 n2,
    binding_at a (enc_context ds rev) M n M0 n0 ctx /\
    binding_at b (enc_prop P) M0 n0 M1 n1 goal /\
    binding_at c (enc_evid e) M1 n1 M2 n2 proof /\
    binding_at d (enc_limits L) M2 n2 N l limits /\
    below l N /\ extends M N /\
    fetch N ctx = Some (enc_context ds rev) /\ fetch N goal = Some (enc_prop P) /\
    fetch N proof = Some (enc_evid e) /\ fetch N limits = Some (enc_limits L).

Definition local_frame (N : heap) l g := (l, Cell g (locals_value [])) :: N.
Definition evidence_frame N l g h ga := (h, Cell ga (premises_value [])) :: local_frame N l g.

Definition guards E N l ctx goal proof limits rev P :=
  exists g m gl ga last r a, S l <= m /\ S (S m) <= last /\
    ends (kernel E (check_function "validate_proposition" 0)
      [RLoc ctx; RLoc (at_cell l); RLoc goal; RLoc limits; RVal (VInt (KI 32) 0)])
      (State (local_frame N l 0) (S l)) (Returned (State (local_frame N l g) m) r) /\
    passed r /\
    ends (kernel E (check_function "check_under" 0)
      [RLoc ctx; RLoc (at_cell l); RLoc (at_cell (S m)); RLoc goal; RLoc proof; RLoc limits; RVal (VInt (KI 32) 0)])
      (State (evidence_frame N l (S g) (S m) 0) (S (S m)))
      (Returned (State (evidence_frame N l gl (S m) ga) last) a) /\
    passed a /\
    exists stop, S last <= stop /\
      ends (kernel E (acceptance_function "Acceptance::constructor" 1) [RLoc ctx; RLoc goal])
        (State (evidence_frame N l gl (S m) ga) (S last))
        (Returned (State (evidence_frame N l gl (S m) ga) stop)
          (RVal (VObj C_Acceptance [(F_proposition_, enc_prop P); (F_revision, VShared rev); (F_valid, VBool true)]))).

(* The guard over the arguments runs before the calls: its block is begun on the
   parameters' store at the number after the one the depth test took, and w is
   the number it ends at, which is the cell of the locals. *)
Definition entry_trace E M n a b c d ds rev P e L :=
  exists N l w ctx q k lim,
    parameters M n a b c d ds rev P e L N l ctx q k lim /\
    inspected E N (S l) w ctx q k lim /\
    guards E N w ctx q k lim rev P.

Definition traced_decision E M n a b c d ds rev P e L (r : rv) : Prop :=
  (exists v, r = RVal (VExp (RClass C_Acceptance) (RClass C_Rejection) true v) /\
    v = VObj C_Acceptance [(F_proposition_, enc_prop P); (F_revision, VShared rev); (F_valid, VBool true)] /\
    entry_trace E M n a b c d ds rev P e L) \/
  (exists v, r = RVal (VExp (RClass C_Acceptance) (RClass C_Rejection) false v)).

#[local] Ltac lia ::=
  lazymatch goal with
  | |- ~ _ => first [assumption | apply not_eq_sym; assumption | idtac]
  | |- _ => idtac
  end;
  repeat match goal with X : forall _ _, _ -> ?K _ _ |- _ => clear X | X : ~ _ |- _ => clear X end; Zify.zify; xlia zchecker.
#[local] Unset Lia Cache.
#[local] Set Default Proof Using "All".

(* A copy allocates from its operation counter. A constructor frame
   entered before this copy does not affect its successful result. *)
Lemma copied_at : forall E v M n j,
  ends (copy E v) (State M n) (Returned (State M j) v) ->
  forall N d, copy E v d (State N n) = Some (Returned (State N j) v).
Proof.
  intros * [k Run] N d. specialize (Run k (Nat.le_refl k)).
  unfold copy, chain, acquire, ret in *.
  destruct (copying v), (owns_storage v);
    cbn [next memory] in *; destruct (serve E n 0 (copy_needs v));
    inversion Run; reflexivity.
Qed.

(* The parameter unit spends one turn before copying. The raw constructor
   uses the same counter for its copy after creating this. *)
Lemma acceptance_replay : forall E p q ds rev P M n j,
  below n M -> fetch M p = Some (enc_context ds rev) ->
  fetch M q = Some (enc_prop P) -> S n <= j ->
  ends (copy E (enc_prop P)) (State M (S n)) (Returned (State M j) (enc_prop P)) ->
  pure (kernel E (acceptance_function "Acceptance::constructor" 1) [RLoc p; RLoc q]) M n
    (yields (VObj C_Acceptance [(F_proposition_, enc_prop P); (F_revision, VShared rev); (F_valid, VBool true)])) nothing.
Proof.
  intros * Fresh C G Late Copied. enter.
  repeat lazymatch goal with
    | |- wp (copy _ (enc_prop _)) _ _ (State ?N _) =>
        refine (wp_now _ _ _ _ _ _ _ (copied_at _ _ _ _ _ Copied N) _)
    | |- wp (copy _ (VShared ?r)) _ _ ?s => apply (wp_now _ _ s (VShared r));[reflexivity|]
    | _ => fstep end.
  leave. reflexivity.
Qed.

Definition acceptance_arguments E p q :=
  [Operand Name (ret (RLoc p)) [];
   Operand Action (v <- into E kernel_layout (RClass C_Proposition) (RLoc q); ret (RVal v)) []].

Definition acceptance_finish E (rs : list rv) :=
  match rs with
  | [x;y] => kernel E (acceptance_function "Acceptance::constructor" 1) [x;y]
  | _ => undefined
  end.

Lemma acceptance_codes : forall E p q c M n d,
  in_any_order c (acceptance_arguments E p q) (acceptance_finish E) d (State M n) =
    (v <- into E kernel_layout (RClass C_Proposition) (RLoc q);
      kernel E (acceptance_function "Acceptance::constructor" 1) [RLoc p;RVal v]) d (State M n).
Proof.
  intros. unfold in_any_order, acceptance_arguments. cbn [indexed List.length].
  repeat lazymatch goal with |- context [ordered (S ?m) ?n ?xs] =>
    rewrite (ordered_step _ m n xs); take_digit n (S m); cbn [taken_out]
  end.
  all: cbv beta iota zeta delta [ordered each act gathered found Nat.eqb chain ret].
  all: destruct (into E kernel_layout (RClass C_Proposition) (RLoc q) d (State M n)) as [[]|];reflexivity.
Qed.

(* Keep the actual prepared entry and the raw entry that publication
   clients replay. Only a successful unit supplies the copy witness. *)
Lemma acceptance_group : forall E p q ds rev P M n,
  below n M -> fetch M p = Some (enc_context ds rev) ->
  fetch M q = Some (enc_prop P) -> fits_prop P ->
  pure (among E false (acceptance_arguments E p q) (acceptance_finish E)) M n
    (fun r => yields (VObj C_Acceptance [(F_proposition_, enc_prop P); (F_revision, VShared rev); (F_valid, VBool true)]) r /\
      (exists stop, n <= stop /\
        ends (kernel E (acceptance_function "Acceptance::constructor" 1) [RLoc p;RLoc q])
          (State M n) (Returned (State M stop) r)) /\
      (exists j stop, S n <= j /\ j <= stop /\
        ends (copy E (enc_prop P)) (State M (S n)) (Returned (State M j) (enc_prop P)) /\
        ends (kernel E (acceptance_function "Acceptance::constructor" 1) [RLoc p;RVal (enc_prop P)])
          (State M j) (Returned (State M stop) r))) only_allocation.
Proof.
  intros * Fresh C G Fit. unfold pure, among. cbn [free all_spent joined spent].
  apply wp_unit_codes. intros c.
  apply (NativeCxxUnitRules.wp_same _ (v <- into E kernel_layout (RClass C_Proposition) (RLoc q);
    kernel E (acceptance_function "Acceptance::constructor" 1) [RLoc p;RVal v])).
  - intros d. symmetry. exact (acceptance_codes E p q c M (S n) d).
  - repeat lazymatch goal with
    | |- wp (copy _ _) _ _ _ => fail
    | _ => fstep end.
    apply record_return, wp_copy_once;[copying_tac| |].
    2: { intros k x Late Alloc. exact (conj eq_refl (conj (Nat.le_trans _ _ _ (Nat.le_succ_diag_r n) Late) Alloc)). }
    intros j Late Copied.
    destruct (acceptance_replay E p q ds rev P M n j Fresh C G Late Copied)
      as [[[N stop] r|u e| |] [Raw Good]];try contradiction.
    2: destruct Good as [_ [_ []]].
    destruct Good as [Heap [Later Hr]]. cbn [memory next] in Heap,Later. subst N.
    unfold yields in Hr. subst r. fgo. apply record_return.
    eapply wp_pure.
    + exact (acceptance_prepared
        E p ds rev P M M j (below_later _ _ _ Fresh (Nat.le_trans _ _ _ (Nat.le_succ_diag_r n) Late)) (extends_refl _) C).
    + intros k r L Hr Actual. unfold yields in Hr. subst r. split;[reflexivity|]. split;[cbn;lia|].
      split;[reflexivity|]. split;[now exists stop|]. exists j,k. auto.
    + intros k e L X. split;[reflexivity|]. split;[cbn;lia|exact X].
Qed.

(* Nothing is assumed to begin with: the two buffers hold nothing. *)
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

Lemma check_trace : forall refuse a b c d ds revision P e L M n,
  below n M -> context_fits ds -> fits_prop P -> fits_evid e -> limits_fit L ->
  argument_is (State M n) (enc_context ds revision) a -> argument_is (State M n) (enc_prop P) b ->
  argument_is (State M n) (enc_evid e) c -> argument_is (State M n) (enc_limits L) d ->
  pure (kernel refuse entry_point [a; b; c; d]) M n (traced_decision refuse M n a b c d ds revision P e L) only_allocation.
Proof.
  intros refuse a b c d ds revision P e L M n B Fds FP Fe FL Ga Gb Gc Gd. apply pure_enter. rewrite check_body_binds.
  eapply public_binding; [exact B | exact Ga | reflexivity | right; reflexivity |]. intros M0 p0 n0 B0 L0 X0 F0 Bind0.
  eapply public_binding; [exact B0 | eapply argument_later; [exact Gb | extends_tac] | reflexivity | right; reflexivity |]. intros M1 p1 n1 B1 L1 X1 F1 Bind1.
  eapply public_binding; [exact B1 | eapply argument_later; [exact Gc | extends_tac] | reflexivity | right; reflexivity |]. intros M2 p2 n2 B2 L2 X2 F2 Bind2.
  eapply public_binding; [exact B2 | eapply argument_later; [exact Gd | extends_tac] | reflexivity | right; reflexivity |]. intros M3 p3 n3 B3 L3 X3 F3 Bind3.
  clear Ga Gb Gc Gd. unfold pure.
  eapply (check_enters_whole refuse (kernel refuse) (kernel_beside_itself refuse) p0 p1 p2 p3 P e L M3 n3);
    [exact B3 | exact FP | exact Fe | exact FL | fetch_tac | fetch_tac | exact F3 | | |].
  1: intros m x Lm Ox; split; [reflexivity | split; [exact Lm | exact Ox]].
  1: intros m Lm; split; [reflexivity | split; [exact Lm | right; eexists; reflexivity]].
  intros w Inspected Dmax. pose proof (proj1 Inspected) as Lw. pose proof (below_later _ _ _ B3 (Nat.lt_le_incl _ _ Lw)) as Bw. run_statements. fgo.
  pose proof (fetch_root _ _ _ _ F0 B0) as R0. pose proof (fetch_root _ _ _ _ F1 B1) as R1.
  pose proof (fetch_root _ _ _ _ F2 B2) as R2. pose proof (fetch_root _ _ _ _ F3 B3) as R3.
  apply record_return. apply (wp_alike _ _ _ _ _ _ _ (validate_from_zero type_of_ok describe_kind_ok check_under_ok refuse _ _ _ _)).
  eapply (call_alone refuse (S (native_prop_size P)) (fun Q _ => validate_ok refuse Q) ds L [] (RLoc p0) w (RLoc p1) (RLoc p3) 0 P);
    [lia | public_state | gives_tac | exact FP | away_tac | lia | |].
  2: { intros gl vl m x Lm Ax. cbn [update]; rewrite ?Nat.eqb_refl. destruct x; try discriminate Ax; fgo. }
  intros gl m r Lm V Validation. cbn [update]; rewrite ?Nat.eqb_refl. destruct V as [[[v0 ->] (Q & EQ & VQ)] | (v & -> & (k & text & _ & ->))].
  2: { fgo; try solve [uncaught_storage; leave; reflexivity]. leave. right. eexists. reflexivity. }
  apply encoded_prop in EQ. subst P. fgo.
  apply record_return. apply (wp_alike _ _ _ _ _ _ _ (under_from_zero type_of_ok describe_kind_ok check_under_ok refuse _ _ _ _ _ _)).
  eapply (call_under refuse (check_under_ok refuse) ds L [] [] (RLoc p0) w (S m) (RLoc p1) (RLoc p2) (RLoc p3) 0 Q e);
    [public_state | gives_tac | apply prop_fits_iff; exact FP | away_tac | gives_tac | exact Fe | away_tac | lia | |].
  2: { intros gl' vl ga va m' x Lm' Hx. cbn [update]; rewrite ?Nat.eqb_refl, update_cons by lia; cbn [update]; rewrite ?Nat.eqb_refl.
       destruct Hx as [Hx|Hx]; [destruct x; try discriminate Hx | subst x]; forget_unused; fgo.
       all: try solve [uncaught_storage; leave; reflexivity].
       all: leave; first [reflexivity | right; eexists; reflexivity]. }
  intros gl' ga m' r Lm' V Checking. cbn [update]; rewrite ?Nat.eqb_refl, update_cons by lia; cbn [update]; rewrite ?Nat.eqb_refl.
  destruct V as [[[v1 ->] (k & Ek & Ck)] | (v & -> & (k & text & _ & ->))].
  2: { fgo; try solve [uncaught_storage; leave; reflexivity]. leave. right. eexists. reflexivity. }
  repeat lazymatch goal with
    | |- wp (among _ _ _ _) _ _ _ => fail
    | _ => fstep end.
  eapply wp_pure.
  1: eapply (acceptance_group refuse p0 p1 ds revision (native_of_prop Q)); [below_tac | fetch_tac | fetch_tac | exact FP].
  2: { intros k1 x Lm2 Hx. destruct x; try discriminate Hx; fgo. }
  intros k1 r Lm2 [Hr [Construction _]]. unfold yields in Hr. subst r.
  fgo; try solve [uncaught_storage; leave; reflexivity]. leave. left.
  eexists. split; [reflexivity|]. split; [reflexivity|]. exists M3, n3, w, p0, p1, p2, p3. split; [|split; [exact Inspected|]].
  - exists M0, n0, M1, n1, M2, n2.
    split; [exact Bind0|]. split; [exact Bind1|]. split; [exact Bind2|]. split; [exact Bind3|].
    split; [exact B3|]. split; [extends_tac|].
    split; [eapply fetch_extends; [exact F0|extends_tac]|].
    split; [eapply fetch_extends; [exact F1|extends_tac]|].
    split; [eapply fetch_extends; [exact F2|extends_tac]|exact F3].
  - cbn [update] in Validation, Checking. rewrite ?Nat.eqb_refl in Validation, Checking.
    rewrite update_cons in Checking by lia. cbn [update] in Checking. rewrite ?Nat.eqb_refl in Checking.
    exists gl, m, gl', ga, m', (RVal (VExp RUnit (RClass C_Rejection) true v0)),
      (RVal (VExp RUnit (RClass C_Rejection) true v1)).
    split; [exact Lm|]. split; [exact Lm'|]. split; [exact Validation|].
    split; [now exists v0|]. split; [exact Checking|]. split; [now exists v1|].
    exact Construction.
Qed.
End Public.
