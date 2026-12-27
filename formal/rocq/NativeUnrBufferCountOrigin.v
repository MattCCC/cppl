(* Recover sizes of installed check arguments before retiring the
   temporaries. A storage exception at a growing reserve can be used
   to inspect this boundary independently of the grants. *)

From Stdlib Require Import List String Bool ZArith Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxPlatform NativeCxxLogic
  NativeCxxMachine NativeCxxSemantics NativeKernelProgram NativeKernelEncoding NativeKernelRepresentation
  NativeKernelSoundness NativeKernelArgumentOwners NativeKernelPublicStack NativeKernelOpenObjects NativeKernelOpenCaller
  NativeKernelOpenRefusal NativeKernelAcceptance NativeKernelCheckRefinement NativeKernelSourceDispatch
  KernelEntry NativeObligations NativeUnrTarget NativeUnrMachine NativeUnrPlatforms NativeUnrHost
  NativeUnrEveryPlatform NativeUnrScope NativeUnrEntry NativeUnrBufferJoin NativeUnrBufferStack
  NativeUnrBufferDefinitions NativeUnrBufferActive NativeUnrBufferDimensions NativeUnrBufferFuel
  NativeUnrBufferHandlers NativeUnrBufferUnwind NativeUnrBufferRoots NativeUnrBufferInput.
From CppL Require NativeUnrRun NativeUnrProgram NativeUnrLibrary NativeUnrSource NativeKernelGuardEntry
  NativeKernelGuardWalks NativeKernelCallerLifetime NativeUnrBufferEvidence NativeUnrCalls
  NativeUnrBufferPreceding NativeUnrBufferSlots.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module R := NativeUnrRun.
Module L := NativeUnrLibrary.
Module Text := NativeUnrSource.
Local Abbreviation enter := (NativeUnrHost.entered captured).
Local Abbreviation open := (NativeUnrHost.opened captured).
Local Abbreviation start := entry_point.
Module Walk := NativeKernelGuardWalks.
Module Time := NativeKernelCallerLifetime.

Definition installation (s : state) (args : list rv) :=
  fold_left (fun t r => fst (install t r)) args s.
Definition placed i := installation (store_at i) (arguments i).
Definition top_call (args : list rv) :=
  Text.run_function kernel_names kernel_global kernel_layout kernel_tables
    R.kernel_marks 0%N Walk.check_tree args.
Definition bound_body c p e l :=
  Text.body_in kernel_names kernel_global kernel_layout kernel_tables R.kernel_marks
    Walk.check_scope NativeKernelGuardEntry.check_kind
    (STry (SBlock Walk.check_block) NativeKernelGuardEntry.check_handlers)
    [("limits", LRef (RClass C_CoreLimits) l); ("proof", LRef (RClass C_ProofTerm) e);
      ("proposition", LRef (RClass C_Proposition) p); ("context", LRef (RClass C_Context) c)].

Lemma top_enter : forall args, enter start args = top_call args Return.
Proof.
  intros args. rewrite NativeUnrCalls.same_entered.
  destruct (R.kernel_function_entry _ _ 0%N Walk.check_tree_is) as [Un Eq].
  pose proof (R.kernel_entry_untabled _ _ 0%N Walk.check_tree_is) as Untabled.
  cbn [NativeUnrProgram.Marks.variant] in Un, Eq, Untabled.
  unfold R.kernel_enter, Text.function_body, Text.function_program.
  rewrite Un, Untabled, Eq. cbn [fst snd]. rewrite Walk.check_tree_is. reflexivity.
Qed.

Lemma top_arguments : forall a b c d,
  top_call [a;b;c;d] =
  L.bind_reference kernel_layout (RClass C_Context) a (fun x =>
  L.bind_reference kernel_layout (RClass C_Proposition) b (fun y =>
  L.bind_reference kernel_layout (RClass C_ProofTerm) c (fun z =>
  L.bind_reference kernel_layout (RClass C_CoreLimits) d (bound_body x y z)))).
Proof.
  intros. unfold top_call, Text.run_function, bound_body.
  generalize (Text.body_in kernel_names kernel_global kernel_layout kernel_tables R.kernel_marks).
  intros body. lazy -[L.bind_reference kernel_layout]. reflexivity.
Qed.

Inductive retiring : (rv -> command) -> list frame -> Prop :=
| Public : retiring Return [Caller Return]
| Temporary k K a : retiring k K -> retiring (fun r => Leave (k r)) (Automatic a :: K).

Definition finishing (M : heap) (x : config) :=
  match x with
  | Running c K s => memory s = M /\ exists k r, retiring k K /\ c = k r
  | Unwound _ K s => memory s = M /\ exists k, retiring k K
  | Stopped _ => False
  end.
Definition reaches_exit E M x := exists y, comes E enter open x y /\ finishing M y.

Lemma forward_exit : forall E M x e y,
  (forall n, step E enter open n x = Some (e,y)) ->
  reaches_exit E M y -> reaches_exit E M x.
Proof.
  intros * Step (z & Course & End). exists z. split; [|exact End].
  exact (comes_step _ _ _ _ _ _ _ Step Course).
Qed.

Lemma exposed_exit : forall E M s K p v k, fetch (memory s) p = Some v ->
  reaches_exit E M (Running (Peek p k) K s) -> reaches_exit E M (Running (k v) K s).
Proof.
  intros E M s K p v k F (y & Course & Done).
  inversion Course as [|? ? ? _ All]; subst.
  - destruct Done as (_ & f & a & Ret & Eq). destruct Ret; discriminate.
  - exists y. split; [|exact Done]. apply (All 0 (Action Access)).
    cbn [step perform]. now rewrite F.
Qed.

Lemma top_exit : forall E args s (P : rv -> Prop),
  pure (kernel (R.choosing_as E) start args) (memory s) (next s) P only_allocation ->
  forall k K, retiring k K -> reaches_exit E (memory s) (Running (top_call args k) K s).
Proof.
  intros E args [M n] P (o & [d Ends] & Good) k K Ret.
  specialize (Ends (S d) (Nat.le_succ_diag_r _)).
  pose proof (NativeUnrProgram.realizes_run_function E (R.choosing_as E) (R.answers_alike E)
    R.widest ltac:(unfold R.widest; lia) (R.tries_none E) (R.orders_alike E)
    R.kernel_enter kernel_names kernel_global kernel_layout kernel_tables R.kernel_marks
    (S d) _ (R.kernel_entered E (S d) d) R.kernel_marked R.kernel_tabled 0%N Walk.check_tree args
    (R.kernel_function_plain _ _ Walk.check_tree_is) (State M n)) as Run.
  unfold kernel in Ends. cbn [kernel_at] in Ends. unfold kernel_body in Ends.
  rewrite Walk.check_tree_is in Ends.
  cbn [memory next] in Ends. rewrite Ends in Run.
  destruct o as [t r|t ex| |]; try contradiction.
  - exists (Running (k r) K t). split; [rewrite NativeUnrCalls.same_entered, NativeUnrCalls.same_opened; exact (Run k K)|].
    split; [exact (proj1 Good)|]. exists k,r. auto.
  - exists (Unwound ex K t). split; [rewrite NativeUnrCalls.same_entered, NativeUnrCalls.same_opened; exact (leads_comes _ _ _ _ _ _ (Run k K))|].
    split; [exact (proj1 Good)|]. exists k. exact Ret.
Qed.

Lemma bound_reference : forall E s cl fs r k K (body : place -> L.prog rv) M,
  below (next s) (memory s) -> argument_is s (VObj cl fs) r -> retiring k K ->
  (let '(t,p) := install s r in
   forall h H, retiring h H -> below (next t) (memory t) -> extends (memory s) (memory t) ->
   fetch (memory t) p = Some (VObj cl fs) -> reaches_exit E M (Running (body p h) H t)) ->
  reaches_exit E M (Running (L.bind_reference kernel_layout (RClass cl) r body k) K s).
Proof.
  intros * B A Ret Next. pose proof (installed _ _ _ B A) as Bound.
  destruct r as [v|p|p]; cbn [install] in Bound, Next; destruct Bound as (_ & B' & Ext & Read).
  - specialize (A 0). injection A as ->.
    change (reaches_exit E M (Running (L.initialize kernel_layout (RClass cl) (VObj cl fs)
      (fun w => L.with_cell w body k)) K s)).
    unfold L.initialize, L.given. cbn [coerce conversion_depth has_type]. rewrite Pos.eqb_refl.
    eapply forward_exit; [intros; reflexivity|]. apply Next; [exact (Temporary _ _ _ Ret)|assumption..].
  - cbn [L.bind_reference]. unfold L.sequel, L.peek.
    eapply forward_exit; [intros; cbn [step perform]; rewrite Read; reflexivity|].
    cbn [has_type]. rewrite Pos.eqb_refl. apply Next; assumption.
  - cbn [L.bind_reference]. unfold L.sequel, L.peek.
    eapply forward_exit; [intros; cbn [step perform]; rewrite Read; reflexivity|].
    cbn [has_type]. rewrite Pos.eqb_refl. apply Next; assumption.
Qed.

Lemma read_object : forall s p tag fs, fetch (memory s) p = Some (VObj tag fs) ->
  argument_is s (VObj tag fs) (RLoc p).
Proof.
  intros * Read n. cbn [NativeCxxMachine.read]. unfold NativeCxxMachine.load. now rewrite Read.
Qed.

Lemma body_exit : forall E t x y z u fs gs hs ls (P : rv -> Prop),
  fetch (memory t) x = Some (VObj C_Context fs) ->
  fetch (memory t) y = Some (VObj C_Proposition gs) ->
  fetch (memory t) z = Some (VObj C_ProofTerm hs) ->
  fetch (memory t) u = Some (VObj C_CoreLimits ls) ->
  pure (kernel (R.choosing_as E) start [RLoc x; RLoc y; RLoc z; RLoc u])
    (memory t) (next t) P only_allocation ->
  forall k K, retiring k K -> reaches_exit E (memory t) (Running (bound_body x y z u k) K t).
Proof.
  intros * A B C D Good k K Ret.
  pose proof (top_exit E _ _ _ Good k K Ret) as T.
  rewrite top_arguments in T. cbn [L.bind_reference] in T. unfold L.sequel, L.peek in T.
  apply (exposed_exit _ _ _ _ _ _ _ A) in T.
  apply (exposed_exit _ _ _ _ _ _ _ B) in T.
  apply (exposed_exit _ _ _ _ _ _ _ C) in T.
  exact (exposed_exit _ _ _ _ _ _ _ D T).
Qed.

Lemma argument_extended : forall s t v r, extends (memory s) (memory t) ->
  argument_is s v r -> argument_is t v r.
Proof.
  intros [M n] [N m] v r H F. exact (argument_later _ _ _ _ _ _ F H).
Qed.

Lemma initial_exit : forall E s a b c d fs gs hs ls (P : rv -> Prop),
  below (next s) (memory s) ->
  argument_is s (VObj C_Context fs) a ->
  argument_is s (VObj C_Proposition gs) b ->
  argument_is s (VObj C_ProofTerm hs) c ->
  argument_is s (VObj C_CoreLimits ls) d ->
  (forall x y z u M n, below n M ->
    argument_is (State M n) (VObj C_Context fs) (RLoc x) ->
    argument_is (State M n) (VObj C_Proposition gs) (RLoc y) ->
    argument_is (State M n) (VObj C_ProofTerm hs) (RLoc z) ->
    argument_is (State M n) (VObj C_CoreLimits ls) (RLoc u) ->
    pure (kernel (R.choosing_as E) start [RLoc x; RLoc y; RLoc z; RLoc u]) M n P only_allocation) ->
  reaches_exit E (memory (installation s [a;b;c;d])) (Running (Invoke start [a;b;c;d] Return) [] s).
Proof.
  intros * Below A B C D Good.
  eapply forward_exit; [intros; reflexivity|]. rewrite top_enter, top_arguments.
  unfold installation. cbn [fold_left].
  refine (bound_reference _ _ _ _ _ _ _ _ _ Below A Public _).
  destruct (install s a) as [s1 x]. cbn [fst]. intros k1 K1 R1 B1 E1 F1.
  refine (bound_reference _ _ _ _ _ _ _ _ _ B1 (argument_extended _ _ _ _ E1 B) R1 _).
  destruct (install s1 b) as [s2 y]. cbn [fst]. intros k2 K2 R2 B2 E2 F2.
  pose proof (extends_trans _ _ _ E1 E2) as Ext2.
  refine (bound_reference _ _ _ _ _ _ _ _ _ B2 (argument_extended _ _ _ _ Ext2 C) R2 _).
  destruct (install s2 c) as [s3 z]. cbn [fst]. intros k3 K3 R3 B3 E3 F3.
  pose proof (extends_trans _ _ _ Ext2 E3) as Ext3.
  refine (bound_reference _ _ _ _ _ _ _ _ _ B3 (argument_extended _ _ _ _ Ext3 D) R3 _).
  destruct (install s3 d) as [s4 u]. cbn [fst]. intros k4 K4 R4 B4 E4 F4.
  pose proof (fetch_extends _ _ _ _ F1 (extends_trans _ _ _ E2 (extends_trans _ _ _ E3 E4))) as X.
  pose proof (fetch_extends _ _ _ _ F2 (extends_trans _ _ _ E3 E4)) as Y.
  pose proof (fetch_extends _ _ _ _ F3 E4) as Z.
  refine (body_exit E s4 _ _ _ _ _ _ _ _ P X Y Z F4 _ _ _ R4).
  apply Good; [exact B4|apply read_object; assumption..].
Qed.

(* A second use of the public proof at the installed store leaves
   its four parameters alive at the cut, even for by-value inputs. *)
Theorem checking_exit : forall i E, checking i -> owed i ->
  reaches_exit E (memory (placed i)) (launched i (symbol i)).
Proof.
  intros i E Check Ow. pose proof (checking_ready _ Check Ow) as Ready.
  destruct i as [c im|x|c im|x]; try contradiction.
  - destruct Ready as (B & A1 & A2 & A3 & A4 & R1 & R2 & R3 & R4).
    apply lies_representable, context_member_fits in R1. apply lies_representable, prop_fits' in R2.
    apply lies_representable, evidence_fits in R3. apply lies_representable, limits_member_fit in R4.
    refine (initial_exit E _ _ _ _ _ _ _ _ _ (replayable (definitions c) (revision c) (limits c)
      (goal c) (evidence c)) B A1 A2 A3 A4 _).
    intros x y z u M n Bound.
    exact (check_replayable type_of_ok describe_kind_holds check_under_holds (R.choosing_as E)
      _ _ _ _ _ _ _ _ _ M n Bound R1 R2 R3 R4).
  - destruct Ready as [(B & A1 & A2 & A3 & A4 & _ & _ & _ & R4) Gap].
    apply open_representable, limits_member_fit in R4.
    refine (initial_exit E _ _ _ _ _ _ _ _ _ (fun r => r = NativeKernelGuardEntry.rejected
      (gap_rejection (open_goal c) (open_limits c))) B A1 A2 A3 A4 _).
    intros x y z u M n Bound A B' C D.
    exact (gap_refused (R.choosing_as E) _ _ _ _ _ _ _ _ _ M n Bound R4 A B' C D Gap).
Qed.

(* No retired parameter can reappear when a continuation runs.
   The same store facts apply to ordinary and exceptional control. *)
Lemma step_progress : forall E run apply n x e y s t,
  O.store_of x = Some s -> O.store_of y = Some t ->
  step E run apply n x = Some (e,y) -> Time.live s -> Time.advances_store s t.
Proof.
  intros E run apply n [c K w|ex K w|o] e y s t Here There One Live;
    try discriminate One; injection Here as ->; cbn [step] in One.
  - destruct c; cbn [perform] in One;
      repeat match type of One with context [match ?v with _ => _ end] => destruct v eqn:? end;
      unfold wrong in One; injection One as _ <-; try discriminate There; injection There as <-;
      try solve [apply Time.same_store; [exact Live|reflexivity|cbn [tick next]; lia]].
    + refine (proj1 (Time.write_progress _ _ structural p v 0 Live _)).
      unfold NativeCxxMachine.store. now rewrite Heqo.
    + exact (Time.start_local _ _ Live).
    + exact (proj1 (Time.end_local _ _ _ Live Heqo)).
  - unfold unwind in One.
    repeat match type of One with context [match ?v with _ => _ end] => destruct v eqn:? end;
      unfold wrong in One; injection One as _ <-; try discriminate There; injection There as <-;
      try solve [apply Time.same_store; [exact Live|reflexivity|apply Nat.le_refl]].
    exact (proj1 (Time.end_local _ _ _ Live Heqo)).
Qed.

Lemma steps_progress : forall E run apply x es y,
  runs E run apply x es y -> forall s t, O.store_of x = Some s -> O.store_of y = Some t ->
  Time.live s -> Time.advances_store s t.
Proof.
  intros * Path. induction Path as [x|n x e y es z One Run IH]; intros s t A B Live.
  - rewrite A in B. injection B as <-. exact (Time.same_store _ _ Live eq_refl (Nat.le_refl _)).
  - destruct (O.store_of y) as [u|] eqn:C.
    + pose proof (step_progress _ _ _ _ _ _ _ _ _ A C One Live) as P.
      exact (Time.store_trans _ _ _ P (IH _ _ eq_refl B (proj1 (proj2 P)))).
    + destruct y as [| |[]]; try discriminate.
      all: match goal with Run : runs _ _ _ (Stopped _) _ _ |- _ =>
         apply stopped_rests in Run as [_ ->]; discriminate end.
Qed.

Lemma checking_live : forall i, checking i -> owed i -> Time.live (store_at i).
Proof.
  intros [c im|x|c im|x] Check Ow; try contradiction.
  - exact (proj1 (proj1 (caller_exact c im) (proj1 Ow))).
  - exact (proj1 (open_caller_live _ _ _ (proj1 Ow))).
Qed.

Lemma release_extends : forall s a t, Time.live s -> release a s = Some t ->
  extends (memory t) (memory s).
Proof.
  intros s a t Live Release b c Look.
  assert (Diff : b <> a).
  { intros ->. rewrite (proj2 (proj2 (Time.end_local _ _ _ Live Release))) in Look. discriminate. }
  now rewrite <- (NativeUnrBufferEvidence.release_spares _ _ _ _ Release Diff).
Qed.

Definition pending k K := retiring k K \/ (k = Return /\ K = []).
Definition at_exit M x :=
  match x with
  | Running c K s => extends (memory s) M /\ exists k r, pending k K /\ c = k r
  | Unwound _ K s => extends (memory s) M /\ exists k, pending k K
  | Stopped _ => True
  end.

Lemma exit_step : forall E run apply n x e y M s, O.store_of x = Some s ->
  step E run apply n x = Some (e,y) -> Time.live s -> at_exit M x -> at_exit M y.
Proof.
  intros E run apply n [c K w|ex K w|o] e y M s Here One Live Tail;
    try discriminate One; injection Here as ->.
  - destruct Tail as (Ext & k & r & [Ret|[-> ->]] & ->).
    + destruct Ret as [|k K a Ret].
      * injection One as _ <-. split; [exact Ext|]. exists Return,r. split; [right; auto|reflexivity].
      * cbn [step perform] in One. destruct (release a s) as [t|] eqn:Rel;
          injection One as _ <-; [|exact I].
        split; [exact (extends_trans _ _ _ (release_extends _ _ _ Live Rel) Ext)|].
        exists k,r. split; [left; exact Ret|reflexivity].
    + injection One as _ <-. exact I.
  - destruct Tail as (Ext & k & [Ret|[-> ->]]).
    + destruct Ret as [|k K a Ret].
      * injection One as _ <-. split; [exact Ext|]. exists Return. right. auto.
      * cbn [step unwind] in One. destruct (release a s) as [t|] eqn:Rel;
          injection One as _ <-; [|exact I].
        split; [exact (extends_trans _ _ _ (release_extends _ _ _ Live Rel) Ext)|].
        exists k. left. exact Ret.
    + injection One as _ <-. exact I.
Qed.

Lemma just_finished : forall M x, finishing M x -> at_exit M x.
Proof.
  intros M [c K s|ex K s|o] Done; [| |contradiction].
  - destruct Done as (Eq & k & r & Ret & C). subst M.
    split; [apply extends_refl|]. exists k,r. split; [left; exact Ret|exact C].
  - destruct Done as (Eq & k & Ret). subst M.
    split; [apply extends_refl|]. exists k. left. exact Ret.
Qed.

Lemma still_or_left : forall E x es y, runs E enter open x es y ->
  forall M s, O.store_of x = Some s -> Time.live s -> reaches_exit E M x \/ at_exit M x ->
  reaches_exit E M y \/ at_exit M y.
Proof.
  intros * Path. induction Path as [x|n x e y es z One Run IH]; intros M s Here Live H; [exact H|].
  destruct (O.store_of y) as [u|] eqn:There.
  2: { destruct y as [| |[]]; try discriminate.
       all: apply stopped_rests in Run as [_ ->]; right; exact I. }
  refine (IH _ _ eq_refl (proj1 (proj2 (step_progress _ _ _ _ _ _ _ _ _ Here There One Live))) _).
  destruct H as [(w & Course & Done)|At].
  2: { right. exact (exit_step _ _ _ _ _ _ _ _ _ Here One Live At). }
  inversion Course as [|? ? ? _ All]; subst.
  - right. refine (exit_step _ _ _ _ _ _ _ _ _ Here One Live _).
    exact (just_finished _ _ Done).
  - left. exists w. exact (conj (All _ _ _ One) Done).
Qed.

Lemma after_release : forall E M ex a K s t,
  Time.live s -> release a s = Some t ->
  reaches_exit E M (Unwound ex (Automatic a :: K) s) ->
  extends (memory s) M \/ lookup a M = None.
Proof.
  intros * Live Rel (y & Course & End).
  inversion Course as [|? ? ? _ All]; subst.
  - left. destruct End as [Eq _]. rewrite Eq. apply extends_refl.
  - assert (One : step E enter open 0 (Unwound ex (Automatic a :: K) s) =
        Some (EndCell a, Unwound ex K t)).
    { cbn [step unwind]. now rewrite Rel. }
    destruct (leads_run _ _ _ _ _ _ (All _ _ _ One)) as (es & Run & _).
    destruct (Time.end_local _ _ _ Live Rel) as (P & Bound & Absent).
    assert (Finish : exists u, O.store_of y = Some u /\ memory u = M).
    { destruct y; [| |contradiction]; eexists; split; [reflexivity|exact (proj1 End)|reflexivity|exact (proj1 End)]. }
    destruct Finish as (u & U & <-).
    right. exact (Time.retired_forever _ _ _ (steps_progress _ _ _ _ _ _ Run t u eq_refl U
      (proj1 (proj2 P))) Bound Absent).
Qed.

Lemma parameter_release : forall i G sigma ex a K s t, checking i -> owed i ->
  led i G (sigma,Unwound ex (Automatic a :: K) s) -> release a s = Some t ->
  extends (memory s) (memory (placed i)) \/ lookup a (memory (placed i)) = None.
Proof.
  intros * Check Ow Run Rel.
  destruct (led_reaches _ _ _ (checking_ready _ Check Ow) Run) as (start0 & pi & R0).
  destruct (reaches_runs _ _ _ _ _ _ R0) as (es & Path).
  pose proof (checking_live _ Check Ow) as Live.
  pose proof (steps_progress _ _ _ _ _ _ Path _ s eq_refl eq_refl Live) as P.
  destruct (still_or_left _ _ _ _ Path _ _ eq_refl Live
    (or_introl (checking_exit i _ Check Ow))) as [Before|After].
  - exact (after_release _ _ _ _ _ _ _ (proj1 (proj2 P)) Rel Before).
  - left. exact (proj1 After).
Qed.

(* The original unwind proof forgets temporaries at the boundary.
   Follow releases only up to the one retiring the requested parameter. *)
Lemma parameter_size : forall i K, Forall handler_or_cleanup K ->
  forall G sigma ex s q m, checking i -> owed i -> storage_failure ex = true ->
  led i G (sigma,Unwound ex K s) ->
  next (store_at i) <= root q ->
  lookup (root q) (memory (placed i)) <> None ->
  dimension (fetch (memory s) q) = Some m ->
  dimension (fetch (memory (placed i)) q) = Some m.
Proof.
  intros i K Pass. induction Pass as [|f K F _ IH]; intros G sigma ex s q m Check Ow Fail Run High Has Dim.
  - rewrite (checking_raised _ _ _ _ _ Check Ow (unwound_one _ _ _ _ _ _ _ _ Run eq_refl)) in Dim.
    destruct (fetch (memory (store_at i)) q) as [v|] eqn:Read; [|discriminate].
    exact (False_rect _ (proj1 (Nat.lt_nge _ _) (fetch_root _ _ _ _ Read (initial_below _ Check Ow)) High)).
  - destruct f.
    + destruct (release a s) as [t|] eqn:Release.
      2: { exfalso. eapply (checking_safe i _ (sigma,Stopped Undefined) Check Ow); [|left; reflexivity].
           eapply unwound_one; [exact Run|]. cbn [unwind]. rewrite Release. reflexivity. }
      destruct (parameter_release _ _ _ _ _ _ _ _ Check Ow Run Release) as [Ext|Gone].
      * destruct (fetch (memory s) q) as [v|] eqn:Read; [|discriminate].
        now rewrite (fetch_extends _ _ _ _ Read Ext).
      * assert (Apart : root q <> a) by (intros Eq; apply Has; now rewrite Eq).
        refine (IH _ _ ex t q m Check Ow Fail _ High Has _).
        -- eapply unwound_one; [exact Run|]. cbn [unwind]. rewrite Release. reflexivity.
        -- unfold fetch. now rewrite (NativeUnrBufferEvidence.release_spares _ _ _ _ Release Apart).
    + specialize (F ex Fail). refine (IH _ _ ex s q m Check Ow Fail _ High Has Dim).
      eapply unwound_one; [exact Run|]. cbn [unwind]. rewrite F. reflexivity.
    + exact (False_rect _ (checking_safe _ _ _ Check Ow
        (unwound_one _ _ _ _ _ _ _ _ Run eq_refl) (or_intror eq_refl))).
    + destruct F as (j & p & [-> | ->] & ->).
      * destruct (cleanup_step _ _ _ _ _ _ _ Run) as [H Back].
        exact (IH H sigma ex s q m Check Ow Fail Back High Has Dim).
      * destruct (fuel_discharged i Check Ow ex p K s (ex_intro _ G (ex_intro _ sigma Run)))
          as (t & Same & H & sigma' & Back).
        exact (IH H sigma' ex t q m Check Ow Fail Back High Has (eq_trans (eq_sym (Same q)) Dim)).
    + exact (False_rect _ (checking_safe _ _ _ Check Ow
        (unwound_one _ _ _ _ _ _ _ _ Run eq_refl) (or_intror eq_refl))).
    + exact (IH _ _ ex s q m Check Ow Fail (unwound_one _ _ _ _ _ _ _ _ Run eq_refl) High Has Dim).
    + exact (IH _ _ ex s q m Check Ow Fail (unwound_one _ _ _ _ _ _ _ _ Run eq_refl) High Has Dim).
Qed.

Lemma installed_cells : forall i args, Forall (supplied_tree i) args ->
  forall s a, a < next (installation s args) ->
  (a < next s /\ lookup a (memory (installation s args)) = lookup a (memory s)) \/
  (next s <= a /\ exists v, lookup a (memory (installation s args)) = Some (Cell 0 v) /\ incoming i v).
Proof.
  intros i args Inputs. induction Inputs as [|r rs One _ IH]; intros s a Bound.
  - left. exact (conj Bound eq_refl).
  - destruct r as [v|p|p]; [|exact (IH _ _ Bound)|exact (IH _ _ Bound)].
    change (installation s (RVal v :: rs)) with (installation (born v s) rs).
    destruct (IH (born v s) _ Bound) as [[B Same]|[B Rest]]; cbn [born next] in B.
    + destruct (Nat.eq_dec a (next s)) as [->|Diff].
      * right. split; [apply Nat.le_refl|]. exists v. split.
        -- rewrite Same. cbn [born memory lookup]. now rewrite Nat.eqb_refl.
        -- destruct One as (x & Read & Good). specialize (Read 0). now injection Read as ->.
      * left. split; [lia|]. rewrite Same. cbn [born memory lookup]. now rewrite (proj2 (Nat.eqb_neq _ _) Diff).
    + right. split; [lia|exact Rest].
Qed.

Definition materialized i q :=
  next (store_at i) <= root q < next (placed i).

Lemma parameter_cell : forall i q, checking i -> owed i -> materialized i q ->
  exists v, lookup (root q) (memory (placed i)) = Some (Cell 0 v) /\ incoming i v.
Proof.
  intros i q Check Ow [Low High].
  destruct (installed_cells _ _ (checking_trees i Check Ow) (store_at i) (root q) High)
    as [[B _]|[_ Here]]; [lia|exact Here].
Qed.

(* A growing reserve makes the original dimensions observable. The
   count need not be read at a whole argument or at version zero. *)
Theorem growing_materialized : forall i G sigma p k K s q v m xs, checking i -> owed i ->
  led i G (sigma,Running (Invoke 95 [RLoc p;RVal (VSize m)] k) K s) ->
  fetch (memory s) p = Some (VVec (RClass C_Proposition) xs) ->
  fetch (memory s) (NativeCxxValue.member q F_facts) = Some v -> size_of v = Some m ->
  (Z.of_nat (List.length xs) < NativeCxxInteger.convert (KU 64) (Z.of_nat m))%Z ->
  materialized i q ->
  NativeUnrKernelMembers.roomy (environment i) (RClass C_Proposition)
    (NativeCxxInteger.convert (KU 64) (Z.of_nat m)) = true.
Proof.
  intros * Check Ow Run Vec Field Size More Temp.
  destruct (parameter_cell i q Check Ow Temp) as (u & Lookup & Tree).
  destruct (reserve_denied (environment i) (next s) (RClass C_Proposition) _ _ More) as [ex Fail].
  destruct (reserve_exception i p s m _ xs ex Vec Fail sigma k K) as (es & (_ & _ & Back) & _).
  destruct (NativeUnrBufferCalls.entered_led i decline _ _ _ _ _ _ _ Run eq_refl) as (H & InCall & _).
  destruct (Back H InCall) as (H' & Thrown & _).
  assert (Has : lookup (root q) (memory (placed i)) <> None) by congruence.
  pose proof (parameter_size i _ (exit_frames _ _ _ _ _ _ Ow Run) H' sigma ex (tick s)
    (NativeCxxValue.member q F_facts) m Check Ow (serve_kind _ _ _ _ _ Fail) Thrown
    (proj1 Temp) Has ltac:(cbn [tick memory]; rewrite Field; exact Size)) as Count.
  destruct (fetch (memory (placed i)) (NativeCxxValue.member q F_facts)) as [w|] eqn:Read;
    [|discriminate].
  destruct (parent_read _ _ _ _ Read) as (parent & Top & Get).
  unfold fetch in Top. rewrite Lookup in Top. destruct (current _ _); [|discriminate].
  exact (incoming_room _ _ _ _ (incoming_part _ _ _ _ Tree Top) Get Count).
Qed.

(* A map row holds two entries of any one type, so the first
   two counts fit on every modeled layout. That implication stops at
   three, even for nested layouts, as the witness below demonstrates. *)
Lemma two_elements : forall E t n, (n <= 2)%Z ->
  (n * object_size E t <= difference_max)%Z.
Proof.
  intros E t n Small.
  pose proof (Z.mul_le_mono_nonneg_r _ _ (object_size E t)
    (Z.lt_le_incl _ _ (object_positive E t)) Small) as L.
  pose proof (row_holds E t t). pose proof (proj2 (row_positive E t t)). lia.
Qed.

Local Open Scope Z_scope.
Definition wide_layout : platform.
Proof.
  refine {| object_size := fun _ => difference_max / 2; object_alignment := fun _ => 1;
    row_size := fun _ _ => difference_max; row_alignment := fun _ _ => 1;
    shared_size := 1; shared_alignment := 1; max_size := fun _ => 2;
    text_limit := difference_max - 1; inline_text := 0;
    spare := fun _ => 0; grown := fun _ wanted => wanted; buffer := fun _ => false;
    refuses := fun _ _ _ => false; turn := fun n => n |}; intros;
    first [exists 0; split; [lia|reflexivity] | exists (difference_max / 2); reflexivity |
      vm_compute; intuition discriminate].
Defined.
Local Close Scope Z_scope.

Theorem three_unlocated : NativeUnrKernelMembers.fit wide_layout /\
  (3 <= 4294967295)%Z /\
  NativeUnrKernelMembers.roomy wide_layout (RClass C_Proposition) 3 = false.
Proof.
  split; [intros c t _; apply Z.le_refl|].
  split; [lia|vm_compute; reflexivity].
Qed.

Lemma growing_borrow : forall i G sigma p k K s q v m xs, checking i -> owed i ->
  led i G (sigma,Running (Invoke 95 [RLoc p;RVal (VSize m)] k) K s) ->
  fetch (memory s) p = Some (VVec (RClass C_Proposition) xs) ->
  fetch (memory s) (NativeCxxValue.member q F_facts) = Some v -> size_of v = Some m ->
  (Z.of_nat (List.length xs) < NativeCxxInteger.convert (KU 64) (Z.of_nat m))%Z ->
  under_argument i (NativeCxxValue.member q F_facts) ->
  NativeUnrKernelMembers.roomy (environment i) (RClass C_Proposition)
    (NativeCxxInteger.convert (KU 64) (Z.of_nat m)) = true.
Proof.
  intros * Check Ow Run Vec Field Size More Borrow.
  pose proof (growing_restore _ _ _ _ _ _ _ _ _ _ Check Ow Run Vec More) as [_ Dims].
  specialize (Dims _ (outside_automatics _ _ _ _ _ _ _ Check Ow Run Borrow)).
  rewrite Field in Dims. cbn [dimension] in Dims. rewrite Size in Dims.
  destruct (fetch (memory (store_at i)) (NativeCxxValue.member q F_facts)) as [w|] eqn:Read;
    [|discriminate].
  exact (NativeUnrBufferSlots.boundary_entry _ Check Ow _ _ Borrow Read
    (NativeCxxValue.path q) eq_refl _ (eq_sym Dims)).
Qed.

Definition argument_slot i r :=
  under_argument i r \/ materialized i r.

Theorem oversized_origin : forall i G sigma p k K s m xs, checking i -> owed i ->
  led i G (sigma,Running (Invoke 95 [RLoc p;RVal (VSize m)] k) K s) ->
  fetch (memory s) p = Some (VVec (RClass C_Proposition) xs) ->
  NativeUnrKernelMembers.roomy (environment i) (RClass C_Proposition)
    (NativeCxxInteger.convert (KU 64) (Z.of_nat m)) = false ->
  (2 < NativeCxxInteger.convert (KU 64) (Z.of_nat m))%Z /\
  exists q v h,
    led i G (sigma,Running (Load (NativeCxxValue.member q F_facts) h) K s) /\
    fetch (memory s) (NativeCxxValue.member q F_facts) = Some v /\
    size_of v = Some m /\ h v = Invoke 95 [RLoc p;RVal (VSize m)] k /\
    ((Z.of_nat (List.length xs) < NativeCxxInteger.convert (KU 64) (Z.of_nat m))%Z ->
     ~ argument_slot i (NativeCxxValue.member q F_facts)).
Proof.
  intros * Check Ow Run Vec No.
  split.
  - apply Z.lt_nge. intro Small.
    rewrite (NativeUnrKernelMembers.roomy_by _ _ _ _ fact_part
      (two_elements (environment i) _ _ Small)) in No. discriminate.
  - destruct (NativeUnrBufferPreceding.reserve_last _ _ _ _ _ _ _ Ow Run)
      as (q & v & h & r & n & LoadAt & Field & Size & Args & Call).
    injection Args as _ Eq. apply Nat2Z.inj in Eq. subst n.
    exists q,v,h. split; [exact LoadAt|]. split; [exact Field|].
    split; [exact Size|]. split; [exact Call|].
    intros More [Borrow|Temp].
    + rewrite (growing_borrow _ _ _ _ _ _ _ _ _ _ _ Check Ow Run Vec Field Size More Borrow) in No.
      discriminate.
    + rewrite (growing_materialized _ _ _ _ _ _ _ _ _ _ _ Check Ow Run Vec Field Size More Temp) in No.
      discriminate.
Qed.
