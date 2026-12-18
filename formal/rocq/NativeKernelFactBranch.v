From Stdlib Require Import String List ZArith Lia.
From CppL Require Import Syntax Typing Certificate Checker Linear LinearCanonical CheckedSubstitution
  NativeTypeAdmission NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames
  NativeCxxHeap NativeCxxHeapLogic NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelValues NativeKernelTrees NativeKernelInterface NativeKernelFrameBuffer
  NativeKernelFrameBufferSteps NativeKernelFrameBufferHistory NativeKernelFrameBufferIsolation
  NativeKernelFrameBufferEdits NativeKernelFrameBufferSequence NativeKernelFrameBufferShared
  NativeKernelFrameBufferContext NativeKernelFrameBufferExternal NativeKernelFrameBufferViews
  NativeKernelFactObjects NativeKernelFactActions NativeKernelFactSequence NativeKernelFactHistory
  NativeKernelFactRange NativeKernelFactReplay NativeKernelEvidence NativeKernelChecker NativeKernelCheckLin
  NativeKernelFactEvidence NativeKernelFactSystem NativeKernelLinearSystemMain
  NativeKernelFactLifetime NativeKernelFactConsumption NativeKernelFrameBufferCheck
  NativeKernelFactProjection NativeKernelFrameBufferGrowth NativeKernelFrameBufferAppend NativeKernelFactLayout
  NativeKernelFactTeardown NativeKernelFactScope NativeKernelPropositions NativeKernelLogic.
From CppL Require NativeKernelContainerFailures.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

From CppL Require Import NativeKernelFactFrames NativeKernelFactChecks NativeKernelFactPush NativeKernelFactLoop NativeKernelFactRun.

Definition linear_goal_node v :=
  match v with VAlt 0 _ | VAlt 5 _ => true | _ => false end.

Lemma linear_goal_test : forall P,
  linear_goal_node (enc_prop_node (native_of_prop P)) = is_eq_or_false P.
Proof. destruct P; reflexivity. Qed.

(* Run the storage and recursive parts together on one heap. These
   projections retain the boolean decision, without error formatting. *)
Definition after_rows E ds rev L G goal r :=
  match r with
  | CNext =>
      view <- source_view E propositions 0 ;
      match view with
      | RVal y => with_native_facts E ds rev L G goal y
      | _ => undefined
      end
  | CReturn (RVal (VInt KBool 0%Z)) => ret false
  | _ => undefined
  end.

Definition linear_body E ds rev L G H goal depth :=
  if andb (Nat.leb depth (max_term_depth L)) (linear_goal_node (enc_prop_node goal))
  then
    v <- load fact_vector ;
    match v with
    | VVec _ facts =>
        if Nat.leb (length facts) (max_arithmetic_facts L) then
          source_reserve E propositions 0 (length facts) ;;
          r <- checked_range E ds rev L G H (S depth) ;
          after_rows E ds rev L G goal r
        else ret false
    | _ => undefined
    end
  else ret false.

Definition releasable E fs k s :=
  wp (release_local E) (fun u _ => memory u = proof_storage fs k) (fun _ _ => False) s.

Lemma free_reserved : forall E fs k n M xs j,
  reserved E fs k n M xs -> n <= j -> releasable E fs k (State M j).
Proof.
  intros E fs k n M xs j [Layout [u Live]] Le.
  exact (release_later E fs k (State M n) u xs (length fs) j Layout Live Le).
Qed.

Lemma free_prefix : forall E ds L G H fs k n s,
  held_prefix E ds L G H fs k n s -> releasable E fs k s.
Proof.
  intros E ds L G H fs k n [M j] [Le (i & _ & _ & Live)].
  cbn [next memory] in *. eapply free_reserved; [exact Live|lia].
Qed.

Definition decision E ds L G H P fs k s ok :=
  releasable E fs k s /\ confirmed ds L G H P fs k ok.
Definition abort_rows E fs k s e := releasable E fs k s /\ linear_exception e.

Lemma finish_rows : arithmetic_with_empty -> refutes_refines ->
  forall E ds rev L G H P fs k n s r depth,
  row_context ds L G H depth -> prop_fits P -> is_eq_or_false P = true ->
  fits_evid (NELin fs k) -> checked_exit E ds L G H fs k n s r ->
  wp (after_rows E ds rev L G (native_of_prop P) r)
    (decision E ds L G H P fs k) (abort_rows E fs k) s.
Proof.
  intros Sys Ref E ds rev L G H P fs k n [M j] r depth
    [Ctx [FitL [_ [Types [Size _]]]]] FitP Shape Fit Exit.
  destruct r as [| | |[v| |]]; try contradiction.
  2: { destruct v; try contradiction. match goal with kind : ikind |- _ => destruct kind end;
       try contradiction. match goal with num : Z |- _ => destruct num end; try contradiction.
       apply wp_ret. split; [eapply free_prefix; exact Exit|intros Bad; discriminate]. }
  destruct Exit as [Le [Done Live]]. cbn [next memory] in Le, Live.
  pose proof Live as [_ [u [B [_ [Inp [_ [_ [[d Source] _]]]]]]]].
  cbn [next memory] in B, Inp, Source.
  assert (Inputs : linear_inputs ds L G H P fs k).
  { exact (conj Ctx (conj FitL (conj Size (conj Types (conj FitP (conj Shape (conj Fit Done))))))). }
  apply wp_chain. eapply wp_mono;
    [exact (source_span_input E M j _ _ _ Source)| |intros ? ? []].
  intros t v [-> (y & -> & _ & View)].
  eapply wp_pure; [exact (run_fact_system Sys Ref E ds rev L G H P fs k M j y Inputs
    (below_later n j M B ltac:(lia)) Inp View)| |].
  - intros m ok Later Good. split; [eapply free_reserved; [exact Live|lia]|exact Good].
  - intros m e Later Bad. split; [eapply free_reserved; [exact Live|lia]|exact Bad].
Qed.

Lemma empty_release : forall E fs k n, 2 <= n ->
  releasable E fs k (State (source_locals fs k) n).
Proof.
  intros E fs k n H. exact (release_later E fs k (State (source_locals fs k) 2)
    _ [] 0 n (no_array fs k) (begin_gather E fs k) H).
Qed.

Theorem run_linear_body : arithmetic_with_empty -> refutes_refines ->
  forall E, validate_at E -> check_under_at E ->
  forall ds rev L G H P fs k n depth,
  row_context ds L G H (S depth) -> prop_fits P -> fits_evid (NELin fs k) -> 2 <= n ->
  wp (linear_body E ds rev L G H (native_of_prop P) depth)
    (decision E ds L G H P fs k) (abort_rows E fs k) (State (source_locals fs k) n).
Proof.
  intros Sys Ref E Validate Under ds rev L G H P fs k n depth Ctx FitP Fit Time.
  pose proof (begin_gather E fs k) as Start.
  pose proof (after_failed_copy _ _ _ _ _ _ _ _ _ _ _ Start Time (le_n _)) as Initial.
  unfold linear_body. rewrite linear_goal_test.
  destruct (andb _ _) eqn:Shape.
  2: { apply wp_ret. split; [now apply empty_release|intros Bad; discriminate]. }
  apply Bool.andb_true_iff in Shape as [_ Shape].
  apply wp_chain. eapply wp_load;
    [exact (proj1 (facts_range (source_locals fs k) n fs k eq_refl))|reflexivity|].
  unfold fact_rows. rewrite length_map.
  destruct (Nat.leb (length fs) (max_arithmetic_facts L)).
  2: { apply wp_ret. split; [now apply empty_release|intros Bad; discriminate]. }
  apply wp_chain. eapply wp_mono;
    [eapply NativeKernelContainerFailures.simultaneous;
      [exact (reserve_collection _ _ _ _ _ _ _ Fit Initial)
      |exact (reserve_layout _ _ _ _ _ Fit Initial (no_array fs k))]| |].
  2: { intros [M m] e [[_ (es & Bounds & _)] [Same Bad]].
       cbn [memory next action_time] in Same, Bounds. subst M.
       pose proof (chronological_bounds _ _ _ Bounds). split; [apply empty_release; lia|now left]. }
  intros [M m] _ [[_ (es & W & _ & Live & _)] Layout].
  assert (Res : reserved E fs k m M []) by (split; [exact Layout|eexists; exact Live]).
  apply wp_chain. eapply wp_mono;
    [exact (run_checked_range E Validate Under _ rev _ _ _ _ _ _ _ _ Ctx Fit Res)| |].
  - intros t r End. exact (finish_rows Sys Ref E _ rev _ _ _ _ _ _ _ _ _ _ Ctx FitP Shape Fit End).
  - intros t e [Prefix Bad]. split; [eapply free_prefix; exact Prefix|exact Bad].
Qed.
