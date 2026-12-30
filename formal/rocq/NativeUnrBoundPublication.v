(* Move the Context just checked and retain its Acceptance. Through
   subsequent source constructors, assignments and retirements, the
   revision identifies both the exact definitions and the issued
   proposition, even in the presence of unrelated caller cells. *)
From Stdlib Require Import List ZArith Bool Arith Lia.
From CppL Require Import Syntax NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeCxxLogic NativeCxxTokens NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  KernelEntry NativeObligations NativeKernelLent NativeKernelLentPlaces NativeKernelLentDefine
  NativeKernelLentCheck NativeKernelReachedTokens NativeKernelCapabilityMembers
  NativeUnrTarget NativeUnrMachine NativeUnrRun NativeUnrLentMachine NativeUnrContextPlace
  NativeUnrRevisionHistory NativeUnrLentPublication NativeUnrOwnedPublication NativeUnrMemberHistory
  NativeUnrPublicationHistory NativeUnrCapabilityMove NativeCxxHeap NativeUnrBufferMachine
  NativeUnrTableMachine NativeUnrTableLogic NativeUnrSpecialSource NativeUnrSpecialGoals
  NativeUnrSpecialAcceptance.
From CppL Require NativeCxxFrames NativeKernelDefine NativeKernelTokens NativeKernelAdmittedContexts.
Import ListNotations.
Local Open Scope nat_scope.

(* The second write is at the same place, including its generation. *)
Lemma overwrite : forall M N p v w, fetch M p = Some v -> (forall a b, v <> VPair a b) ->
  assign false M p w = Some N -> forall u, assign false N p u = assign false M p u.
Proof.
  intros M N [a g q] v w Read Shape First u.
  unfold fetch, assign in *. cbn [root NativeCxxValue.path] in *.
  destruct (lookup a M) as [[j obj]|] eqn:L; [|discriminate].
  destruct (current _ _) eqn:C in Read; [|discriminate].
  rewrite C in First |- *. cbn [generation contents] in *.
  destruct (path_set q w obj) as [new|] eqn:SetAt; [|discriminate]. injection First as <-.
  rewrite (NativeCxxFrames.update_same _ _ _ _ L).
  unfold current in *. cbn [generation contents] in *.
  rewrite C, (NativeKernelDefine.path_set_set q obj v w u new Read Shape SetAt).
  destruct (path_set q u obj); [now rewrite NativeCxxFrames.update_update|reflexivity].
Qed.

(* Once the receiver has moved out, the rest of the caller store can
   already be accounted for at the clock from before the definition. *)
Lemma remainder : forall beyond x g f es t M,
  past_names kernel_names beyond -> reached (store_before x) -> lendable x g f -> is_loan x g f ->
  runs (host x) kernel_enter kernel_open (define_start beyond x g) es (Stopped (Returned t success)) ->
  assign false (memory t) (reached_by x g) VMoved = Some M ->
  reached (State M (next (store_before x))).
Proof.
  intros beyond x g f es t M Past R H Loan Define Move.
  destruct (define_every_place beyond x g f Past H (lent_named _ _ _ Loan)) as (o & W & _ & Run).
  destruct (leads_ends _ _ _ _ _ _ Run _ _ Define) as [<- _].
  unfold define_result in W. unfold is_loan in Loan. rewrite Loan in W.
  destruct W as (_ & N & Passed & [(d & token & _ & _ & _ & As & _)|(e & Bad & _)]); [|discriminate].
  destruct H as (_ & F & _ & _ & Apart & _).
  assert (Before : reached (State N (next (store_before x))) /\
    fetch N (reached_by x g) = Some (under f (context_before x))).
  { unfold handed_over in Passed. destruct (definition_argument x) as [v|q|q] eqn:D;
      try (subst N; split; [now destruct (store_before x)|exact F]).
    split; [exact (reached_assign _ false q VMoved N R ltac:(discriminate) Passed)|].
    rewrite (apart_reads_as_before _ _ _ _ _ Passed); [exact F|].
    intros Same. destruct (Apart _ eq_refl (eq_sym Same)) as [X Y]. exact (conj Y X). }
  rewrite (overwrite _ _ _ _ _ (proj2 Before) (context_differs x f) As) in Move.
  exact (reached_assign _ false _ VMoved _ (proj1 Before) ltac:(discriminate) Move).
Qed.

Definition placed c M t :=
  born (context_held c) (State M (next t)).

Lemma context_passes : forall c t p h, reached t ->
  fetch (memory t) p = Some (under h (context_held c)) ->
  forall k, carries k (context_held c) = true -> k < next t.
Proof.
  intros c t p h R F k Carr.
  pose proof (fetch_under _ _ _ _ F (proj1 (NativeKernelTokens.tokens_below_under _) (reached_below _ R))) as Under.
  apply Under. rewrite <- NativeKernelTokens.carries_same. exact Carr.
Qed.

Definition bound_objects c M t cap v :=
  unique_origin (placed c M t) cap v (revision c) /\
  forall u, member_history (born cap (placed c M t)) u ->
    forall a j ds, lookup a (memory u) = Some (Cell j (enc_context ds (revision c))) ->
      ds = definitions c.

Lemma bind_objects : forall c M t result v token,
  revision c = Some token -> token < next t -> publication c result v ->
  reached (placed c M t) ->
  (forall a cell, lookup a M = Some cell -> carries token (contents cell) = false) ->
  exists cap, result = RVal (VExp (RClass C_Acceptance) (RClass C_Rejection) true cap) /\
    claim cap = Some (v,revision c) /\ bound_objects c M t cap v.
Proof.
  intros c M t result v token Rev Time Pub R Older.
  assert (Absent : forall a cell w, lookup a (memory (placed c M t)) = Some cell ->
    claim (contents cell) <> Some (w,revision c)).
  { intros a obj w L Claim. cbn [placed born next memory lookup] in L.
    destruct (Nat.eqb a (next t)); [injection L as <-; discriminate Claim|].
    pose proof (Older _ _ L) as Old. apply claim_shape in Claim. rewrite Claim, Rev in Old.
    cbn [acceptance_object carries] in Old. rewrite Nat.eqb_refl, Bool.orb_true_r in Old. discriminate. }
  destruct (only_publication c result v (placed c M t) token Pub Rev (Nat.lt_lt_succ_r _ _ Time) R Absent)
    as (cap & Eq & Claim & Unique).
  exists cap. split; [exact Eq|]. split; [exact Claim|]. split; [exact Unique|].
  intros u Hist a j ds Read.
  pose proof (proj1 (Unique _ (Initial _))) as Born.
  pose proof (proj2 (proj2 (members_preserve _ _ Born Hist)) _ _ Read) as From.
  cbn [contents] in From.
  destruct From as [Empty|[Bad|(b & z & L)]]; [rewrite Rev in Empty; discriminate|discriminate|].
  cbn [placed born memory next lookup] in L. destruct (Nat.eqb b (S (next t))).
  - apply claim_shape in Claim. rewrite Claim in L. discriminate.
  - destruct (Nat.eqb b (next t)).
    + symmetry. apply (NativeKernelAdmittedContexts.context_definitions_unique _ _ (revision c) (revision c)).
      unfold context_held in L. congruence.
    + pose proof (Older _ _ L) as Old. rewrite Rev in Old.
      cbn [contents enc_context carries] in Old. rewrite Nat.eqb_refl, Bool.orb_true_r in Old. discriminate.
Qed.

Theorem moved_publication : forall beyond x g f es c h fs t r v,
  past_names kernel_names beyond -> reached (store_before x) -> lendable x g f -> is_loan x g f ->
  runs (host x) kernel_enter kernel_open (define_start beyond x g) es (Stopped (Returned (before c) success)) ->
  at_reference c (reached_by x g) h ->
  runs (machine c) kernel_enter kernel_open (check_start beyond c) fs (Stopped (Returned t r)) ->
  verdict_of r = Publishes v ->
  publication c r v /\ owned c r v t /\ proposition_object v /\
  forall a D op j, let z := HStore t a D op j in
  exists M cap, moved_at t (reached_by x g) (under h (context_held c)) M /\
    first_named (RVal (under h (context_held c))) = RVal (context_held c) /\
    r = RVal (VExp (RClass C_Acceptance) (RClass C_Rejection) true cap) /\
    claim cap = Some (v,revision c) /\ bound_objects c M t cap v /\
    forall E batch, twp E kernel_special (moving batch (Raw (at_cell (next t))))
      (lent_store z (under h (context_held c))) (fun ns u x' =>
        ns = [] /\ x' = Normal (context_held c) /\ blocks u = D /\
        (forall points, stands points (memory (blocks u)) VMoved (enc_context [] None) []) /\
        returned_empty beyond t (reached_by x g) h (under h (context_held c)) (client u)).
Proof.
  intros beyond x g f es c h fs t r v Past R H Loan Define Ref Check Verdict.
  destruct (defined_result_owned _ _ _ _ _ _ _ _ _ _ _ _ Past H Loan Define eq_refl Ref Check Verdict)
    as (Mem & Later & Pub & Own).
  destruct (fresh_before_check _ _ _ _ _ _ _ Past R H Loan Define Ref)
    as (Rc & token & Rev & Fresh & _).
  split; [exact Pub|]. split; [exact Own|]. split.
  - destruct Pub as (P & k & cap & _ & _ & -> & _). apply encoded_proposition_object.
  - intros a D op j z. pose proof (proj1 (resume_unchanged _ _ Rc Mem (Nat.lt_le_incl _ _ Later))) as Rt.
    pose proof (held_named _ _ _ (proj2 Ref)) as K.
    destruct Ref as [_ (_ & _ & _ & F & _)].
    change (fetch (memory (before c)) (reached_by x g) = Some (under h (context_held c))) in F.
    rewrite <- Mem in F.
    destruct (context_transfer beyond z (reached_by x g) h (definitions c) (revision c)
      (reached_cells_below _ Rt) F K) as (M & Get & Named & Transfer).
    assert (Move : assign false (memory (before c)) (reached_by x g) VMoved = Some M)
      by (rewrite <- Mem; exact (proj1 Get)).
    pose proof (remainder _ _ _ _ _ _ _ Past R H Loan Define Move) as Left.
    pose proof (proj1 (proj2 Fresh _ Left (le_n _))) as Old.
    assert (Placed : reached (placed c M t)).
    { apply reached_keep.
      - exact (reached_assign _ false _ VMoved _ Rt ltac:(discriminate) (proj1 Get)).
      - exact (context_passes _ _ _ _ Rt F). }
    destruct (bind_objects c M t r v token Rev (Nat.lt_trans _ _ _ (proj2 (proj1 Fresh)) Later) Pub Placed Old)
      as (cap & Eq & Claim & Bound).
    exists M, cap. exact (conj Get (conj Named (conj Eq (conj Claim (conj Bound Transfer))))).
Qed.
