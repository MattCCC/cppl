(* A refusal by the depth test or the input guard cannot enter
   check_under or validate_proposition. First realize the public call
   with a dispatcher that would get stuck there. Then transport its
   defined exit along each step of the actual execution. *)
From Stdlib Require Import List String Bool ZArith Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxPlatform NativeCxxLogic
  NativeCxxMachine NativeCxxSemantics NativeCxxDepth NativeKernelProgram NativeKernelEncoding NativeKernelRepresentation
  NativeKernelSoundness NativeKernelArgumentOwners NativeKernelPublicStack NativeKernelOpenObjects NativeKernelOpenCaller NativeKernelOpenCoverage
  NativeKernelOpenRefusal NativeKernelAcceptance NativeKernelCheckRefinement NativeKernelSourceDispatch
  KernelEntry NativeObligations NativeUnrTarget NativeUnrMachine NativeUnrPlatforms NativeUnrHost
  NativeUnrEveryPlatform NativeUnrScope NativeUnrEntry NativeUnrBufferJoin NativeUnrBufferStack
  NativeUnrBufferDefinitions NativeUnrBufferActive NativeUnrBufferDimensions NativeUnrBufferFuel
  NativeUnrBufferHandlers NativeUnrBufferUnwind NativeUnrBufferRoots NativeUnrBufferInput
  NativeKernelGuardCalls NativeKernelDepth NativeKernelLogic NativeKernelInterface NativeUnrRealize.
From CppL Require NativeUnrRun NativeUnrProgram NativeUnrLibrary NativeUnrSource NativeKernelGuardEntry
  NativeKernelGuardWalks NativeUnrCalls NativeUnrBufferCountOrigin NativeUnrMarks NativeUnrBufferReview.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module R := NativeUnrRun.
Module X := NativeUnrProgram.
Module Text := NativeUnrSource.
Module Marks := NativeUnrMarks.
Module Gate := NativeKernelGuardEntry.
Module C := NativeUnrBufferCountOrigin.
Module Walk := NativeKernelGuardWalks.
Local Abbreviation marks := R.kernel_marks.
Local Abbreviation enter := (NativeUnrHost.entered captured).
Local Abbreviation open := (NativeUnrHost.opened captured).
Local Opaque kernel_names kernel_layout kernel_tables kernel_functions.

Definition helper j := NativeUnrBufferReview.client_number j || Pos.eqb j 319.
Definition public j := helper j || Pos.eqb j 321 || Pos.eqb j 320.
Lemma guard_helpers : kept_tables helper kernel_tables = true /\
  kept_tables public kernel_tables = true /\ kept_function public kernel_names Walk.check_tree = true /\
  forallb (fun row => negb (helper (fst row)) || kept_function helper kernel_names (snd row)) kernel_functions = true.
Proof. vm_compute. repeat split; reflexivity. Qed.

(* Keep every implicit member. The heap invariant rules out table
   entries separately, including inside captured lambdas. *)
Definition allowed j :=
  match Marks.mark_at marks j, Marks.table_at marks j with
  | None,None => Pos.eqb j entry_point || helper (fst (Marks.entry_of (Marks.mk_limit marks) j))
  | _,_ => true
  end.
Definition guarded j args :=
  if allowed j then R.kernel_enter j args else Stuck Control.
Lemma marked : forall j mk args, Marks.mark_at marks j = Some mk ->
  guarded j args = Text.member_program kernel_layout kernel_tables marks j mk args Return.
Proof.
  intros * M. unfold guarded, allowed. rewrite M. exact (R.kernel_marked j mk args M).
Qed.
Lemma tabled : forall j u args, Marks.table_at marks j = Some u ->
  guarded j args = Text.table_program kernel_layout kernel_tables marks j u args Return.
Proof.
  intros * M. unfold guarded, allowed. rewrite M. destruct (Marks.mark_at marks j);exact (R.kernel_tabled j u args M).
Qed.
Definition limited (call : positive -> list rv -> exec rv) j args : exec rv := if helper j then call j args else undefined.
Lemma helper_closure : forall i f, kernel_function i = Some f -> helper i = true ->
  kept_function helper kernel_names f = true.
Proof.
  intros i f Eq Accept. unfold kernel_function in Eq.
  destruct (table_lookup i kernel_functions) as [g|] eqn:Found;[|discriminate].
  destruct (at_heap_level g); [discriminate|]. injection Eq as ->.
  pose proof (proj1 (forallb_forall _ _) (proj2 (proj2 (proj2 guard_helpers))) _
    (Marks.lookup_in _ _ _ _ Found)) as Kept. cbn [fst snd] in Kept.
  now rewrite Accept in Kept.
Qed.

Lemma helper_realized : forall E near depth i code args,
  realizes E guarded R.kernel_open near (limited (kernel_at (R.choosing_as E) depth) i args)
    (Text.call (Marks.variant (Marks.mk_limit marks) i code) args).
Proof.
  intros E near depth. induction depth as [|depth IH]; intros i code args; unfold limited at 1;
    destruct (helper i) eqn:Outside; try apply realizes_undefined; [apply realizes_diverge|].
  cbn [kernel_at]. unfold kernel_body. destruct (kernel_function i) as [f|] eqn:F; [|apply realizes_undefined].
  destruct (R.kernel_function_entry i f code F) as [Un En].
  apply (X.realizes_invoke E guarded kernel_names kernel_global kernel_layout kernel_tables marks near _ _ args
    (Text.run_function kernel_names kernel_global kernel_layout kernel_tables marks code f args)).
  2: { unfold guarded, allowed. rewrite Un, (R.kernel_entry_untabled i f code F), En.
       cbn [fst]. rewrite Outside, orb_true_r. unfold R.kernel_enter, Text.function_body, Text.function_program.
       rewrite Un, (R.kernel_entry_untabled i f code F), En. cbn [fst snd]. rewrite F. reflexivity. }
  intros s. pose proof (X.realizes_run_function E (R.choosing_as E) (R.answers_alike E) R.widest
    ltac:(unfold R.widest; lia) (R.tries_none E) (R.orders_alike E)
    guarded kernel_names kernel_global kernel_layout kernel_tables marks near _ IH marked tabled code f args
    (R.kernel_function_plain i f F) s) as Run.
  assert (Pres : forall j xs, helper j = true -> follows (fun _ => True) near near
    (kernel_at (R.choosing_as E) depth j xs) (limited (kernel_at (R.choosing_as E) depth) j xs)).
  { intros j xs H. unfold limited. rewrite H. exact (kernel_at_follows _ _ (fun _ _ _ _ _ => I)
      (fun _ _ => I) _ _ (le_n near) _ _ j xs (le_n depth)). }
  pose proof (kept_run_function (R.choosing_as E) (fun _ => True) (fun _ _ _ _ _ => I) (fun _ _ => I) _ _ (le_n near)
    _ kernel_global kernel_layout _ _ _ _ Pres (proj1 guard_helpers) f args (helper_closure i f F Outside) s) as Transfer.
  destruct (run_function kernel_names kernel_global kernel_layout (R.choosing_as E) kernel_tables (kernel_at (R.choosing_as E) depth) f args near s) as [[t r|t e| |]|];try exact I.
  - rewrite Transfer in Run. exact Run.
  - rewrite (proj1 Transfer) in Run. exact Run.
Qed.

Definition refuse_other E j args := if Gate.beside_checks j then kernel E j args else undefined.
Lemma limited_public : forall E d args,
  follows (fun _ => True) d d
    (kernel_body E (refuse_other E) entry_point args)
    (kernel_body E (limited (kernel_at E d)) entry_point args).
Proof.
  intros E d args. unfold kernel_body. rewrite Walk.check_tree_is.
  refine (kept_run_function E (fun _ => True) (fun _ _ _ _ _ => I) (fun _ _ => I) d d (le_n d)
    _ _ _ _ _ _ public _ (proj1 (proj2 guard_helpers)) _ args (proj1 (proj2 (proj2 guard_helpers)))).
  intros j xs P. unfold public in P. unfold refuse_other, limited.
  change (Gate.beside_checks j) with (negb (Pos.eqb j 321 || Pos.eqb j 320)).
  destruct (Pos.eqb j 321) eqn:B.
  - apply Pos.eqb_eq in B. subst j. change (helper 321) with false. apply follows_undefined.
  - destruct (Pos.eqb j 320) eqn:A.
    + apply Pos.eqb_eq in A. subst j. change (helper 320) with false. apply follows_undefined.
    + rewrite !orb_false_r in P. rewrite P. cbn [negb orb].
      intros t. exact (kernel_follows E (fun _ => True) (fun _ _ _ _ _ => I) (fun _ _ => I) d d j xs (le_n d) t).
Qed.

Definition stops E s args :=
  exists o, comes E guarded R.kernel_open (Running (Invoke entry_point args Return) [] s) (Stopped o) /\
    match o with Returned _ _ | Raised _ _ => True | _ => False end.
Lemma stop_public : forall E s args,
  pure (kernel_body (R.choosing_as E) (refuse_other (R.choosing_as E)) entry_point args)
    (memory s) (next s) (fun _ => True) only_allocation ->
  stops E s args.
Proof.
  intros E [M n] args (o & [d Ends] & Good). specialize (Ends d (le_n _)).
  pose proof (limited_public (R.choosing_as E) d args (State M n)) as Transfer.
  cbn [memory next] in Ends. rewrite Ends in Transfer.
  assert (Result : kernel_body (R.choosing_as E) (limited (kernel_at (R.choosing_as E) d)) entry_point args
    d (State M n) = Some o) by (destruct o; [exact Transfer|exact (proj1 Transfer)|exact Transfer|exact Transfer]).
  unfold kernel_body in Result. rewrite Walk.check_tree_is in Result.
  pose proof (X.realizes_run_function E (R.choosing_as E) (R.answers_alike E) R.widest
    ltac:(unfold R.widest;lia) (R.tries_none E) (R.orders_alike E)
    guarded kernel_names kernel_global kernel_layout kernel_tables marks d _ (helper_realized E d d)
    marked tabled 0%N Walk.check_tree args (R.kernel_function_plain _ _ Walk.check_tree_is) (State M n)) as Run.
  rewrite Result in Run.
  assert (Eq : guarded entry_point args = C.top_call args Return).
  { unfold guarded. change (allowed entry_point) with true.
    rewrite <- NativeUnrCalls.same_entered. exact (C.top_enter args). }
  exists o. split; [|destruct o; first [exact I|contradiction]].
  eapply comes_step; [intros;reflexivity|]. rewrite Eq.
  destruct o as [t r|t e| |];try contradiction.
  - eapply comes_trans; [exact (Run Return [Caller Return])|].
    do 2 (eapply comes_step; [intros; reflexivity|]). apply Arrived. exact I.
  - eapply comes_trans; [exact (leads_comes _ _ _ _ _ _ (Run Return [Caller Return]))|].
    do 2 (eapply comes_step; [intros; reflexivity|]). apply Arrived. exact I.
Qed.

Lemma refused_stops : forall E a b c d ds revision P e L M n,
  below n M -> limits_fit L ->
  argument_is (State M n) (enc_context ds revision) a -> argument_is (State M n) (enc_any_prop P) b ->
  argument_is (State M n) (enc_any_evid e) c -> argument_is (State M n) (enc_limits L) d ->
  Gate.entry_answer P e L <> CNext -> stops E (State M n) [a;b;c;d].
Proof.
  intros * B FL Ga Gb Gc Gd Refused. apply stop_public. rewrite Gate.check_body_binds.
  cbn [memory next].
  eapply pure_argument; [exact B | exact Ga | reflexivity | right; reflexivity |]. intros M0 p0 n0 B0 L0 X0 F0.
  eapply pure_argument; [exact B0 | eapply argument_later; [exact Gb | extends_tac] | reflexivity | right; reflexivity |]. intros M1 p1 n1 B1 L1 X1 F1.
  eapply pure_argument; [exact B1 | eapply argument_later; [exact Gc | extends_tac] | reflexivity | right; reflexivity |]. intros M2 p2 n2 B2 L2 X2 F2.
  eapply pure_argument; [exact B2 | eapply argument_later; [exact Gd | extends_tac] | reflexivity | right; reflexivity |]. intros M3 p3 n3 B3 L3 X3 F3.
  unfold pure.
  assert (Same : Gate.kernel_beside (R.choosing_as E) (refuse_other (R.choosing_as E))).
  { intros j args Ok. unfold refuse_other. now rewrite Ok. }
  apply (Gate.check_enters _ _ Same p0 p1 p2 p3 P e L M3 n3);
    [exact B3 | exact FL | fetch_tac | fetch_tac | exact F3 | | |].
  - intros m x Lm Ox. exact (conj eq_refl (conj Lm Ox)).
  - intros m r Lm Answer. exact (conj eq_refl (conj Lm I)).
  - intros w Answer. contradiction.
Qed.

Lemma gap_stops : forall c im E, owed (CheckGap c im) ->
  stops E (store_at (CheckGap c im)) (arguments (CheckGap c im)).
Proof.
  intros c im E Ow. destruct (checking_ready _ (I : checking (CheckGap c im)) Ow) as
    [(B & A1 & A2 & A3 & A4 & _ & _ & _ & R4) Gap].
  apply open_representable, limits_member_fit in R4.
  cbn [store_at arguments]. destruct (open_before c) as [M n].
  refine (refused_stops E _ _ _ _ _ _ _ _ _ _ _ B R4 A1 A2 A3 A4 _).
  unfold Gate.entry_answer, Gate.guard_answer. destruct (Gate.full_depth _);[discriminate|].
  destruct Gap as [W|W]; rewrite W;[discriminate|]. destruct (walk_prop _);discriminate.
Qed.

Definition accepts x :=
  match x with Running (Invoke j _ _) _ _ => allowed j = true | _ => True end.
Definition clean E x :=
  exists o, comes E guarded R.kernel_open x (Stopped o) /\ o <> Undefined.
Lemma legal : forall E x, clean E x -> accepts x.
Proof.
  intros E [c K s| |stopped] (o & Path & Safe);try exact I. destruct c;try exact I.
  cbn [accepts]. destruct (allowed i) eqn:Ok;[reflexivity|].
  inversion Path as [|? ? ? _ Steps]; subst.
  specialize (Steps 0 _ _ eq_refl).
  unfold guarded in Steps. rewrite Ok in Steps.
  inversion Steps as [|? ? ? _ More];subst.
  pose proof (stopped_leads _ _ _ _ _ _ (More 0 _ _ eq_refl)) as End.
  injection End as ->. contradiction.
Qed.

Lemma clean_after : forall E x e y pick,
  clean E x -> step E enter open pick x = Some (e,y) -> clean E y.
Proof.
  intros E x e y pick Good Step.
  pose proof (legal E x Good) as Accept.
  destruct Good as (o & Path & Safe). exists o. split;[|exact Safe].
  inversion Path as [|? ? ? _ More]; subst;[discriminate|].
  apply (More pick e). rewrite NativeUnrCalls.same_entered, NativeUnrCalls.same_opened in Step.
  destruct x as [c K s| |];try exact Step. destruct c;try exact Step.
  cbn [accepts] in Accept. cbn [step perform]. unfold guarded. rewrite Accept. exact Step.
Qed.
Lemma clean_prefix : forall E x es z,
  runs E enter open x es z -> clean E x -> clean E z.
Proof.
  intros * Run. induction Run as [|pick x e y es z One _ IH];[trivial|].
  intro Good. apply IH. exact (clean_after E x e y pick Good One).
Qed.

Lemma refused_prefix : forall i init pi d,
  NativeUnrAdaptive.reaches drawing reply event count (stepping i) pi (begun i init) d ->
  clean (replying (environment i) pi) (launched i (symbol i)) ->
  clean (replying (environment i) pi) (snd d).
Proof.
  intros * Past. induction Past as [|x e y Path IH Step];[trivial|].
  intro Start. refine (clean_prefix _ _ [e] _ _ (IH Start)).
  exact (course_runs (environment i) enter open pi x [e] y
    (NativeUnrAdaptive.Go _ _ _ _ _ _ _ _ _ _ _ Step (NativeUnrAdaptive.Still _ _ _ _ _ _ _))).
Qed.

Lemma gap_prefix : forall c im init pi d,
  let i := CheckGap c im in
  owed i -> NativeUnrAdaptive.reaches drawing reply event count (stepping i) pi (begun i init) d ->
  clean (replying (environment i) pi) (snd d).
Proof.
  intros c im init pi d i Ow Past. apply (refused_prefix i init pi d Past).
  destruct (gap_stops c im (replying (environment i) pi) Ow) as (o & Path & End).
  exists o. split;[exact Path|]. destruct o; first [discriminate|contradiction].
Qed.

Lemma full_stops : forall c im E, owed (Check c im) -> Gate.full_depth (limits c) = true ->
  stops E (store_at (Check c im)) (arguments (Check c im)).
Proof.
  intros c im E Ow Full. destruct (checking_ready _ (I : checking (Check c im)) Ow) as
    (B & A1 & A2 & A3 & A4 & _ & R2 & R3 & R4).
  apply lies_representable, prop_fits' in R2. apply lies_representable, evidence_fits in R3.
  apply lies_representable, limits_member_fit in R4.
  rewrite <- (proj2 (prop_is_open _ R2)) in A2. rewrite <- (proj2 (evid_is_open _ R3)) in A3.
  cbn [store_at arguments]. destruct (before c) as [M n].
  refine (refused_stops E _ _ _ _ _ _ _ _ _ _ _ B R4 A1 A2 A3 A4 _).
  unfold Gate.entry_answer. rewrite Full. discriminate.
Qed.

Definition refused i :=
  match i with
  | Check c _ => Gate.full_depth (limits c) = true
  | CheckGap _ _ => True
  | _ => False
  end.
Theorem refused_calls : forall i init pi d, owed i -> refused i ->
  NativeUnrAdaptive.reaches drawing reply event count (stepping i) pi (begun i init) d ->
  clean (replying (environment i) pi) (snd d).
Proof.
  intros i init pi d Ow Early Past. destruct i as [c im| |c im|];try contradiction.
  - apply (refused_prefix _ _ _ _ Past).
    destruct (full_stops c im (replying (environment (Check c im)) pi) Ow Early) as (o & Path & End).
    exists o. split;[exact Path|]. destruct o; first [discriminate|contradiction].
  - exact (gap_prefix c im init pi d Ow Past).
Qed.
