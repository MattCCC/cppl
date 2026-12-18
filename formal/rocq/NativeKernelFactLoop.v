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

From CppL Require Import NativeKernelFactFrames NativeKernelFactChecks NativeKernelFactPush.

Definition verified_push E ds rev L n depth p :=
  ok <- verify_row E ds rev L n depth p ;
  if ok then external_source E propositions 0 (member p F_proposition) ;; ret CNext
  else ret (CReturn (RVal (VBool false))).

Definition live_rows E ds L G H fs k n i s :=
  S (S n) <= next s /\
  Forall (fact_ok ds L G H) (firstn i fs) /\
  exists gl ga M, memory s = stacks_for n gl ga G H M /\
    reserved E fs k n M (statements (firstn i fs)).

Definition interrupted E ds L G H fs k n s :=
  S (S n) <= next s /\
  exists l a M i, memory s = on_top n l a M /\
    i < length fs /\ Forall (fact_ok ds L G H) (firstn i fs) /\
    reserved E fs k n M (statements (firstn i fs)).

Definition loop_exit E ds L G H fs k n s r :=
  match r with
  | CNext => live_rows E ds L G H fs k n (length fs) s
  | CReturn (RVal (VInt KBool 0%Z)) => interrupted E ds L G H fs k n s
  | _ => False
  end.

Definition loop_throw E ds L G H fs k n s x :=
  interrupted E ds L G H fs k n s /\ linear_exception x.

Lemma next_statement : forall fs i p e, nth_error fs i = Some (p,e) ->
  length (statements (firstn i fs)) = i /\
  nth_error (statements fs) i = Some (enc_prop p) /\
  statements (firstn (S i) fs) = statements (firstn i fs) ++ [enc_prop p].
Proof.
  intros fs i p e At. unfold statements. split.
  - rewrite !length_map, length_firstn, Nat.min_l; [reflexivity|].
    assert (i < length fs) by (apply nth_error_Some; congruence). lia.
  - split; [now rewrite !nth_error_map, At|].
    rewrite (lin_firstn _ _ _ _ At), !map_app. reflexivity.
Qed.

(* Check the actual elements in the proof object's range. A failed
   validation, a non-equality, or a failed subproof stops the loop
   before its push. The already checked prefix survives unwinding. *)
Theorem run_verified_rows : forall E, validate_at E -> check_under_at E ->
  forall ds rev L G H depth fs k n s,
  row_context ds L G H depth -> fits_evid (NELin fs k) ->
  live_rows E ds L G H fs k n 0 s ->
  wp (for_each (map fact_row_at (seq 0 (length fs))) (verified_push E ds rev L n depth))
    (loop_exit E ds L G H fs k n) (loop_throw E ds L G H fs k n) s.
Proof.
  intros E Validate Under ds rev L G H depth fs k n s Ctx Fit Start.
  eapply (wp_for_each (live_rows E ds L G H fs k n));
    [exact Start| |rewrite length_map, length_seq; exact (fun _ R => R)].
  intros i p [V j] Index [Time [Done (gl & ga & M & Eq & Res)]].
  cbn [memory next] in Time, Eq. subst V. rewrite nth_error_map, nth_error_seq in Index.
  destruct (Nat.ltb_spec i (length fs)) as [Lt|Past]; [|discriminate].
  injection Index as <-.
  destruct (nth_error fs i) as [[q e]|] eqn:At; [|apply nth_error_None in At; lia].
  destruct (next_statement _ _ _ _ At) as [Len [Read More]].
  pose proof Res as [_ [u [B [_ [Inp _]]]]]. cbn [memory next] in B, Inp.
  assert (Stop : forall l a t, j <= next t -> memory t = on_top n l a M ->
    interrupted E ds L G H fs k n t).
  { intros l a t Le Same. split; [lia|]. exists l,a,M,i. auto. }
  unfold verified_push. apply wp_chain. eapply wp_mono;
    [exact (validate_and_check E Validate Under ds rev L G H depth fs k n gl ga M j i q e
      Ctx B Time Inp Fit At)| |].
  2: { intros t x [Le [(l & a & New) Bad]]. split; [eapply Stop; eassumption|exact Bad]. }
  intros [W m] [|] [Le [(h & b & New) Good]]; cbn [memory next] in Le, New; subst W.
  2: { apply wp_ret. cbn [loop_exit VBool Z.b2z]. eapply Stop; [exact Le|reflexivity]. }
  specialize (Good eq_refl).
  assert (Read' : nth_error (statements fs) (length (statements (firstn i fs))) = Some (enc_prop q))
    by now rewrite Len.
  pose proof (push_under_stacks E _ _ _ _ _ _ G H h b m Fit Res Read' ltac:(lia)) as Push.
  rewrite Len in Push. apply wp_chain. eapply wp_mono; [exact Push| |].
  - intros t r [Later (N & Same & Live)]. apply wp_ret.
    split; [lia|]. split.
    + rewrite (lin_firstn _ _ _ _ At). apply Forall_app. split; [exact Done|now constructor].
    + exists h,b,N. now rewrite More.
  - intros t x [Later [Same Fail]]. split; [eapply Stop; [lia|exact Same]|now left].
Qed.
