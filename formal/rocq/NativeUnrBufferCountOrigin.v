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

(* The only changes while placing the four public parameters are
   extensions of the store. Retain the steps for arbitrary choices. *)
Definition installs x y :=
  match x, y with
  | Running _ _ s, Running _ _ t => extends (memory s) (memory t)
  | _, _ => False
  end.

Lemma reference_steps : forall (P : config -> Prop) s cl fs r k K (body : place -> L.prog rv),
  (forall x e y, (match x with Running (Invoke _ _ _) _ _ => False | _ => True end) ->
    (forall E pick, NativeUnrMachine.step E enter open pick x = Some (e,y)) -> installs x y -> P y -> P x) ->
  below (next s) (memory s) -> argument_is s (VObj cl fs) r -> retiring k K ->
  (let '(t,p) := install s r in
   forall h H, retiring h H -> below (next t) (memory t) -> extends (memory s) (memory t) ->
   fetch (memory t) p = Some (VObj cl fs) -> P (Running (body p h) H t)) ->
  P (Running (L.bind_reference kernel_layout (RClass cl) r body k) K s).
Proof.
  intros * Back B A Ret Next. pose proof (installed _ _ _ B A) as Bound.
  destruct r as [v|p|p]; cbn [install] in Bound, Next; destruct Bound as (_ & B' & Ext & Read).
  - specialize (A 0). injection A as ->.
    change (P (Running (L.initialize kernel_layout (RClass cl) (VObj cl fs)
      (fun w => L.with_cell w body k)) K s)).
    unfold L.initialize, L.given. cbn [coerce conversion_depth has_type]. rewrite Pos.eqb_refl.
    eapply Back; [exact I|intros; reflexivity|exact Ext|]. apply Next; [exact (Temporary _ _ _ Ret)|assumption..].
  - cbn [L.bind_reference]. unfold L.sequel, L.peek.
    eapply Back; [exact I|intros; cbn [NativeUnrMachine.step perform]; rewrite Read; reflexivity|exact Ext|].
    cbn [has_type]. rewrite Pos.eqb_refl. apply Next; assumption.
  - cbn [L.bind_reference]. unfold L.sequel, L.peek.
    eapply Back; [exact I|intros; cbn [NativeUnrMachine.step perform]; rewrite Read; reflexivity|exact Ext|].
    cbn [has_type]. rewrite Pos.eqb_refl. apply Next; assumption.
Qed.

Lemma reference_path : forall (P : config -> Prop) s cl fs r k K (body : place -> L.prog rv),
  (forall x e y, (match x with Running (Invoke _ _ _) _ _ => False | _ => True end) ->
    (forall E pick, NativeUnrMachine.step E enter open pick x = Some (e,y)) -> P y -> P x) ->
  below (next s) (memory s) -> argument_is s (VObj cl fs) r -> retiring k K ->
  (let '(t,p) := install s r in
   forall h H, retiring h H -> below (next t) (memory t) -> extends (memory s) (memory t) ->
   fetch (memory t) p = Some (VObj cl fs) -> P (Running (body p h) H t)) ->
  P (Running (L.bind_reference kernel_layout (RClass cl) r body k) K s).
Proof.
  intros * Back B A Ret Next. refine (reference_steps _ _ _ _ _ _ _ _ _ B A Ret Next).
  intros. eapply Back; eassumption.
Qed.

Lemma bound_reference : forall E s cl fs r k K (body : place -> L.prog rv) M,
  below (next s) (memory s) -> argument_is s (VObj cl fs) r -> retiring k K ->
  (let '(t,p) := install s r in
   forall h H, retiring h H -> below (next t) (memory t) -> extends (memory s) (memory t) ->
   fetch (memory t) p = Some (VObj cl fs) -> reaches_exit E M (Running (body p h) H t)) ->
  reaches_exit E M (Running (L.bind_reference kernel_layout (RClass cl) r body k) K s).
Proof.
  intros * B A Ret Next.
  refine (reference_path (reaches_exit E M) _ _ _ _ _ _ _ _ B A Ret Next).
  intros x e y _ Run. exact (forward_exit E M x e y (Run E)).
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

Lemma installed_body : forall (P : config -> Prop) s a b c d fs gs hs ls,
  (forall x e y, (forall E pick, NativeUnrMachine.step E enter open pick x = Some (e,y)) ->
    installs x y -> P y -> P x) ->
  below (next s) (memory s) ->
  argument_is s (VObj C_Context fs) a ->
  argument_is s (VObj C_Proposition gs) b ->
  argument_is s (VObj C_ProofTerm hs) c ->
  argument_is s (VObj C_CoreLimits ls) d ->
  (let t := installation s [a;b;c;d] in
   forall x y z u k K, retiring k K -> below (next t) (memory t) ->
   fetch (memory t) x = Some (VObj C_Context fs) ->
   fetch (memory t) y = Some (VObj C_Proposition gs) ->
   fetch (memory t) z = Some (VObj C_ProofTerm hs) ->
   fetch (memory t) u = Some (VObj C_CoreLimits ls) ->
   P (Running (bound_body x y z u k) K t)) ->
  P (Running (Invoke start [a;b;c;d] Return) [] s).
Proof.
  intros * Back Below A B C D Good.
  assert (Reach : forall s cl fs r k K (body : place -> L.prog rv), below (next s) (memory s) ->
      argument_is s (VObj cl fs) r -> retiring k K ->
      (let '(t,p) := install s r in
       forall h H, retiring h H -> below (next t) (memory t) -> extends (memory s) (memory t) ->
       fetch (memory t) p = Some (VObj cl fs) -> P (Running (body p h) H t)) ->
      P (Running (L.bind_reference kernel_layout (RClass cl) r body k) K s)).
  { intros * B0 A0 R0 Rest. refine (reference_steps _ _ _ _ _ _ _ _ _ B0 A0 R0 Rest).
    intros. eapply Back; eassumption. }
  eapply Back; [intros; reflexivity|apply extends_refl|]. rewrite top_enter, top_arguments.
  unfold installation in Good. cbn [fold_left] in Good.
  refine (Reach _ _ _ _ _ _ _ Below A Public _).
  destruct (install s a) as [s1 x]. cbn [fst] in Good. intros k1 K1 R1 B1 E1 F1.
  refine (Reach _ _ _ _ _ _ _ B1 (argument_extended _ _ _ _ E1 B) R1 _).
  destruct (install s1 b) as [s2 y]. cbn [fst] in Good. intros k2 K2 R2 B2 E2 F2.
  pose proof (extends_trans _ _ _ E1 E2) as Ext2.
  refine (Reach _ _ _ _ _ _ _ B2 (argument_extended _ _ _ _ Ext2 C) R2 _).
  destruct (install s2 c) as [s3 z]. cbn [fst] in Good. intros k3 K3 R3 B3 E3 F3.
  pose proof (extends_trans _ _ _ Ext2 E3) as Ext3.
  refine (Reach _ _ _ _ _ _ _ B3 (argument_extended _ _ _ _ Ext3 D) R3 _).
  destruct (install s3 d) as [s4 u]. cbn [fst] in Good. intros k4 K4 R4 B4 E4 F4.
  pose proof (fetch_extends _ _ _ _ F1 (extends_trans _ _ _ E2 (extends_trans _ _ _ E3 E4))) as X.
  pose proof (fetch_extends _ _ _ _ F2 (extends_trans _ _ _ E3 E4)) as Y.
  pose proof (fetch_extends _ _ _ _ F3 E4) as Z.
  exact (Good x y z u k4 K4 R4 B4 X Y Z F4).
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
  refine (installed_body _ _ _ _ _ _ _ _ _ _ _ Below A B C D _).
  - intros x e y Step Ext. exact (forward_exit E _ _ _ _ (Step E)).
  - intros t x y z u k K Ret B4 X Y Z F4.
    refine (body_exit E t x y z u _ _ _ _ P X Y Z F4 _ k K Ret).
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

Lemma installed_shapes : forall detail i args, Forall (checked_argument detail i) args ->
  forall s a, a < next (installation s args) ->
  (a < next s /\ lookup a (memory (installation s args)) = lookup a (memory s)) \/
  (next s <= a /\ exists v, lookup a (memory (installation s args)) = Some (Cell 0 v) /\ checked_value detail i v).
Proof.
  intros detail i args Inputs. induction Inputs as [|r rs One _ IH]; intros s a Bound.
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

Lemma installed_cells : forall i args, Forall (supplied_tree i) args ->
  forall s a, a < next (installation s args) ->
  (a < next s /\ lookup a (memory (installation s args)) = lookup a (memory s)) \/
  (next s <= a /\ exists v, lookup a (memory (installation s args)) = Some (Cell 0 v) /\ incoming i v).
Proof. exact (installed_shapes false). Qed.

Definition materialized i q :=
  next (store_at i) <= root q < next (placed i).

Lemma checked_parameter : forall detail i q, checking i -> owed i -> materialized i q ->
  exists v, lookup (root q) (memory (placed i)) = Some (Cell 0 v) /\ checked_value detail i v.
Proof.
  intros detail i q Check Ow [Low High].
  destruct (installed_shapes _ _ _ (checking_shapes detail i Check Ow) (store_at i) (root q) High)
    as [[B _]|[_ Here]]; [lia|exact Here].
Qed.

Lemma parameter_cell : forall i q, checking i -> owed i -> materialized i q ->
  exists v, lookup (root q) (memory (placed i)) = Some (Cell 0 v) /\ incoming i v.
Proof. exact (checked_parameter false). Qed.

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

From CppL Require Import NativeUnrBufferClosures NativeUnrBufferStatements.
From CppL Require NativeUnrBufferBuild NativeUnrBufferPrograms NativeUnrBufferTableScope
  NativeUnrBufferBindings NativeUnrMarks NativeUnrRunWithin.

(* Track the sole interval between the declaration of facts and its
   reserve. Ordinary frames and handlers continue to use scoped.
   A malformed intermediate value could take the Box arrow, so check
   the actual accessor bodies as well as direct pointer reads. *)
Module Paired.
Local Abbreviation marks := NativeUnrRun.kernel_marks.
Fixpoint reader (c : command) : Prop :=
  match c with
  | Load _ k | Peek _ k => forall v, reader (k v)
  | Part _ _ k | Anchor _ k => forall p, reader (k p)
  | Acquire _ k | Leave k | Enter Noexcept k => reader k
  | Invoke i args k => measurement_call i args /\ forall r, reader (k r)
  | Stuck _ | Raise _ | Return _ => True
  | _ => False
  end.
Local Ltac reader_body n p :=
  let prog := eval vm_compute in (kernel_function n) in
  let code := match prog with Some ?f => f end in
  let Decl := fresh "Decl" in
  assert (Decl : kernel_function n = Some code) by (vm_compute; reflexivity);
  rewrite NativeUnrCalls.same_entered;
  pose proof (NativeUnrRunWithin.entered_function n code 0%N [RLoc p] Decl) as Loaded;
  cbn [NativeUnrMarks.variant] in Loaded;
  rewrite Loaded; clear Loaded Decl.
Lemma read_arrow : forall p, reader (enter 16 [RLoc p]).
Proof.
  intros p. reader_body 16%positive p.
  lazy -[reader kernel_global kernel_names kernel_layout kernel_tables marks Pos.eqb].
  intros v. destruct v; try exact I. destruct (Pos.eqb _ _); [|exact I].
  split; [split; [now right; left|eexists; reflexivity]|intros [|q|]; exact I].
Qed.
Lemma read_truth : forall v k, (forall b, reader (k b)) -> reader (L.truthy v k).
Proof.
  intros v k H. destruct v; try exact I; try apply H.
  all: try match goal with t : ikind |- _ => destruct t end; first [apply H|exact I].
Qed.
Lemma read_test : forall p k, (forall b, reader (k b)) ->
  reader (Text.truth [(9%positive,28%positive)] (RLoc p) k).
Proof.
  intros p k H v. destruct v; try solve [apply read_truth; exact H].
  cbn [for_class]. destruct (Pos.eqb _ _); [|exact I]. split.
  - split; [now right; right; right|eexists; reflexivity].
  - intros [|q|q]; [|intro|intro]; apply read_truth; exact H.
Qed.
Lemma read_point : forall r k, (forall p, reader (k p)) -> reader (L.pointee r k).
Proof. exact (measurement_point reader (fun _ _ H => H) (fun _ _ _ H => H) (fun _ => I)). Qed.
Lemma read_star : forall p k, (forall r, reader (k r)) ->
  reader (Text.dereference [(7%positive,15%positive)] (RLoc p) k).
Proof.
  intros p k H v. destruct v; try solve [apply read_point; intro; apply H].
  cbn [for_class]. destruct (Pos.eqb _ _); [|exact I].
  split; [split; [now right; right; left|eexists; reflexivity]|exact H].
Qed.
Lemma read_get : forall p, reader (enter 18 [RLoc p]).
Proof.
  intros p. reader_body 18%positive p.
  lazy -[reader Text.truth Text.dereference L.throw NativeCxxValue.member L.truthy L.pointee].
  apply read_test. intros []; try exact I. apply read_star. intros [|q|q]; exact I.
Qed.
Lemma read_deref : forall p, reader (enter 15 [RLoc p]).
Proof.
  intros p. reader_body 15%positive p.
  lazy -[reader kernel_global kernel_names kernel_layout kernel_tables marks Pos.eqb].
  intros v. destruct v; try exact I. destruct (Pos.eqb _ _); [|exact I].
  split; [split; [now right; left|eexists; reflexivity]|intros [|q|]; exact I].
Qed.
Lemma read_flag : forall p, reader (enter 28 [RLoc p]).
Proof.
  intros p. rewrite flag_body. intros v. unfold L.copy, L.initialize, L.given.
  destruct (copying v); try exact I.
  match goal with |- context [if ?d then _ else _] => destruct d end;
    unfold L.sequel, L.done, L.acquire; destruct (coerce kernel_layout conversion_depth (RInt KBool) v); exact I.
Qed.
Lemma read_ctor : forall p, reader (enter 83 [RLoc p]).
Proof. intros p. rewrite (NativeUnrBufferCalls.entered_member 83 NativeUnrBufferBuild.birth _ NativeUnrBufferBuild.birth_marked). exact I. Qed.
Lemma reading : forall j args, measurement_call j args -> reader (enter j args).
Proof.
  intros j args [Cases [p ->]]. destruct Cases as [[-> | ->]|[-> | [-> | ->]]];
    [exact (read_ctor p)|exact (read_arrow p)|exact (read_get p)|exact (read_deref p)|exact (read_flag p)].
Qed.

Section Phase.
Variable addr : nat.
Local Instance watch : monitor := UntilReserve addr.
Local Instance full : traversal := Inspect with_closures.
Definition fresh_facts s :=
  lookup addr (memory s) = Some (Cell 0 (VVec (RClass C_Proposition) [])).
Inductive waiting : list frame -> Prop :=
| InOperand k K : stacked K -> (forall r, preparing K (k r)) -> waiting (Caller k :: K)
| InHelper k K : waiting K -> (forall r, reader (k r)) -> waiting (Caller k :: K)
| InQuiet K : waiting K -> waiting (Noexcept :: K).
Definition resting x := @in_frames watch full x.
Definition tracking x := resting x \/
  match x with
  | Running c K s => fresh_facts s /\
      ((stacked K /\ preparing K c) \/ (waiting K /\ reader c))
  | Unwound _ K _ => waiting K
  | Stopped _ => False
  end.
Lemma resume_call : forall args k K s,
  stacked K -> (forall r, scoped K closed (k r)) ->
  framed (Running (enter 95 args) (Caller k :: K) s) ->
  tracking (Running (enter 95 args) (Caller k :: K) s).
Proof.
  intros args k K s Stack Ret (G & [_ Rest] & _). left. exists G.
  apply running_closed; [exact (conj (conj Ret Stack) Rest)|].
  change (@scoped_body full watch (Running (Invoke 95 args k) K s)).
  apply (@NativeUnrBufferPrograms.body_checked full watch),
    (@NativeUnrBufferTableScope.libraries_checked full watch).
  apply (@NativeUnrBufferBindings.source_checked full watch eq_refl (@captured_functions with_closures watch)).
  exact I.
Qed.
Lemma after_read : forall E pick c K s e y, fresh_facts s -> stacked K ->
  preparing K c -> NativeUnrMachine.step E enter open pick (Running c K s) = Some (e,y) ->
  framed y -> tracking y.
Proof.
  intros E pick c K s e y Fresh Stack Reading One.
  destruct c; cbn [preparing] in Reading; try contradiction;
    cbn [NativeUnrMachine.step perform] in One.
  all: repeat match type of One with context [match ?v with _ => _ end] => destruct v eqn:? end;
    unfold wrong in One; injection One as _ <-; intro Frame;
    try solve [left; exists (O.Ghost 0 [] []); exact I | right; split; [exact Fresh|left; split; [exact Stack|apply Reading]]].
  - destruct Reading as [Last [Kept Next]]. right. split; [exact Fresh|left; exact (conj (conj Kept Stack) Next)].
  - destruct (Pos.eqb_spec i 95) as [->|Other].
    + exact (resume_call _ _ _ _ Stack Reading Frame).
    + right. split; [exact Fresh|right]. split; [apply InOperand; [exact Stack|exact (proj2 Reading)]|].
      exact (reading _ _ (proj1 Reading)).
Qed.
Lemma helper_step : forall E pick c K s e y, fresh_facts s -> waiting K ->
  reader c -> NativeUnrMachine.step E enter open pick (Running c K s) = Some (e,y) ->
  tracking y.
Proof.
  intros E pick c K s e y Fresh Stack Reading One.
  destruct c; cbn [reader] in Reading; try contradiction;
    cbn [NativeUnrMachine.step perform] in One.
  7,9: destruct Stack; cbn [perform] in One.
  6: destruct f; try contradiction.
  all: repeat match type of One with context [match ?v with _ => _ end] => destruct v eqn:? end;
    unfold wrong in One; injection One as _ <-;
    try solve [left; exists (O.Ghost 0 [] []); exact I | right; exact Stack
      | right; split; [exact Fresh|right; split; [assumption|first [exact Reading|apply Reading]]]].
  - right. split; [exact Fresh|right; exact (conj (InQuiet _ Stack) Reading)].
  - right. split; [exact Fresh|left]. split; [assumption|auto].
  - right. split; [exact Fresh|right]. split; [assumption|auto].
  - right. split; [exact Fresh|right]. split; [apply InHelper; [exact Stack|exact (proj2 Reading)]|].
    exact (reading _ _ (proj1 Reading)).
Qed.
Lemma helper_unwind : forall E pick ex K s e y, waiting K ->
  NativeUnrMachine.step E enter open pick (Unwound ex K s) = Some (e,y) ->
  framed y -> tracking y.
Proof.
  intros E pick ex K s e y Stack One. destruct Stack; injection One as _ <-; intro Frame.
  - destruct Frame as [G [_ Rest]]. left. exists G. exact (conj H Rest).
  - right. assumption.
  - left. exists (O.Ghost 0 [] []). exact I.
Qed.
Lemma tracking_step : forall E pick x e y,
  tracking x -> NativeUnrMachine.step E enter open pick x = Some (e,y) ->
  framed y -> ~ ~ tracking y.
Proof.
  intros E pick x e y [Rest|Active] One Frame Bad.
  - apply Bad. left. refine (@in_frames_if watch full _ _ x _ _ _ Rest (@entry_reviewed watch _ Rest) One).
    intros v k K s Eq V ret Start Name. subst x v. injection One as _ <-.
    apply Bad. left. destruct Rest as (G & A & src & C & _).
    eexists. eapply forget_birth. eapply declared_now; [exact A|].
    apply C. intros Pre _ _ _ _.
    apply Bad. right. split.
    + unfold fresh_facts. cbn [born memory lookup]. rewrite Name, Nat.eqb_refl. reflexivity.
    + left. exact (conj (conj I (proj1 A)) Pre).
  - apply Bad. destruct x as [c K s|ex K s|]; [|exact (helper_unwind _ _ _ _ _ _ _ Active One Frame)|contradiction].
    destruct Active as [Fresh [[Stack Prep]|[Stack Reading]]].
    + exact (after_read _ _ _ _ _ _ _ Fresh Stack Prep One Frame).
    + exact (helper_step _ _ _ _ _ _ _ Fresh Stack Reading One).
Qed.
Theorem tracking_along : forall i G d, owed i -> led i G d -> ~ ~ tracking (snd d).
Proof.
  intros i G d Ow Run. induction Run as [sigma|G [sigma x] a e d Run IH Step]; intro Bad.
  - apply Bad. left. eexists. exact (@begun_in with_closures watch startable i Ow (include_all _ _)).
  - pose proof (frames_along _ _ _ Ow (LedNext i _ _ _ _ _ Run Step)) as Frame.
    unfold stepping, pace in Step. cbn [snd] in Step.
    destruct (NativeUnrMachine.step _ _ _ _ _) as [[ev y]|] eqn:One; [|discriminate].
    injection Step as <- <-.
    apply IH. intros Now. exact (tracking_step _ _ _ _ _ Now One Frame Bad).
Qed.
End Phase.
Theorem reserve_created : forall i G sigma p n k K s, owed i ->
  led i G (sigma,Running (Invoke 95 [RLoc p;n] k) K s) ->
  lookup (root p) (memory s) = Some (Cell 0 (VVec (RClass C_Proposition) [])).
Proof.
  intros i G sigma p n k K s Ow Run.
  pose proof (tracking_along (root p) _ _ _ Ow Run) as Along.
  assert (Fresh : ~ ~ fresh_facts (root p) s).
  { intros Bad. apply Along. intros [(H & _ & src & (_ & _ & Call) & _)|[F _]].
    - pose proof (@calling_rest with_closures _ _ _ Call) as [Size _].
      exact (proj2 (Size eq_refl eq_refl) _ _ eq_refl _ eq_refl eq_refl).
    - exact (Bad F). }
  unfold fresh_facts in Fresh. destruct (lookup _ _) as [c|]; [|exfalso; apply Fresh; discriminate].
  destruct (NativeCxxOperands.cell_same (0,c) (0,Cell 0 (VVec (RClass C_Proposition) []))) eqn:Same.
  - apply NativeCxxOperands.cell_same_iff in Same. injection Same as ->. reflexivity.
  - exfalso. apply Fresh. intro Eq. injection Eq as ->.
    now rewrite (proj2 (NativeCxxOperands.cell_same_iff _ _) eq_refl) in Same.
Qed.

Theorem reserve_empty : forall i G sigma p n k K s t xs, owed i ->
  led i G (sigma,Running (Invoke 95 [RLoc p;n] k) K s) ->
  fetch (memory s) p = Some (VVec t xs) -> t = RClass C_Proposition /\ xs = [].
Proof.
  intros * Ow Run Read. unfold fetch in Read. rewrite (reserve_created _ _ _ _ _ _ _ _ Ow Run) in Read.
  destruct (current _ _); [|discriminate].
  destruct (NativeCxxValue.path p) as [|[] rest]; try discriminate.
  - injection Read as <- <-. split; reflexivity.
  - match type of Read with path_get (PIdx ?j :: _) _ = _ => destruct j; discriminate end.
Qed.
End Paired.

(* A reserve above the layout bound would have to read a count
   outside all installed argument subobjects, even if the argument
   was passed by value. No extra growth or heap premise is needed. *)
Theorem reserve_outside_parameters : forall i G sigma p k K s m, checking i -> owed i ->
  led i G (sigma,Running (Invoke 95 [RLoc p;RVal (VSize m)] k) K s) ->
  NativeUnrKernelMembers.roomy (environment i) (RClass C_Proposition)
    (NativeCxxInteger.convert (KU 64) (Z.of_nat m)) = false ->
  (2 < NativeCxxInteger.convert (KU 64) (Z.of_nat m))%Z /\
  exists q v h,
    led i G (sigma,Running (Load (NativeCxxValue.member q F_facts) h) K s) /\
    fetch (memory s) (NativeCxxValue.member q F_facts) = Some v /\
    size_of v = Some m /\ h v = Invoke 95 [RLoc p;RVal (VSize m)] k /\
    ~ argument_slot i (NativeCxxValue.member q F_facts).
Proof.
  intros * Check Ow Run No.
  destruct (checking_reserve _ _ _ _ _ _ _ _ Check Ow Run) as (t & xs & l & z & Vec & _).
  destruct (Paired.reserve_empty _ _ _ _ _ _ _ _ _ _ Ow Run Vec) as [-> ->].
  destruct (oversized_origin _ _ _ _ _ _ _ _ _ Check Ow Run Vec No)
    as [N (q & v & h & Ld & Read & Count & Call & Absent)].
  split; [exact N|]. exists q,v,h.
  refine (conj Ld (conj Read (conj Count (conj Call (Absent _))))).
  exact (Z.lt_trans 0 2 _ eq_refl N).
Qed.
