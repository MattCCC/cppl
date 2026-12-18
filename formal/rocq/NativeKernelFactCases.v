From Stdlib Require Import List ZArith Lia.
From CppL Require Import Syntax Certificate NativeTypeAdmission NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames
  NativeCxxHeap NativeCxxHeapLogic NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelValues NativeKernelTrees NativeKernelInterface NativeKernelFrameBuffer
  NativeKernelFrameBufferSteps NativeKernelFrameBufferHistory NativeKernelFrameBufferIsolation
  NativeKernelFrameBufferEdits NativeKernelFrameBufferSequence NativeKernelFrameBufferShared
  NativeKernelFrameBufferContext NativeKernelFrameBufferExternal NativeKernelFrameBufferViews
  NativeKernelFactObjects NativeKernelFactActions NativeKernelFactSequence NativeKernelFactHistory
  NativeKernelFactRange NativeKernelFactReplay NativeKernelFrameBufferGrowth NativeKernelFrameBufferAppend
  NativeKernelPlatforms.
From CppL Require NativeKernelContainerFailures.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* Two frame slots fit. Only a separate copy of the argument vector
   inside the second proposition can request a single Term. *)
Definition fact_policy (deny : bool) :=
  x86_64 Libstdcxx16 (fun _ => Footprint 8 3 ltac:(lia) ltac:(split; [lia|exists 1%Z; reflexivity]))
    (Choices (fun _ => 0) (fun _ wanted => wanted) (fun _ => false)
      (fun _ _ r => andb deny (Z.eqb (bytes r) 144)) (fun _ => 0)).
Definition zero_term := NLit 32 0 0.
Definition fact_one := NEq (RawInt 32 0) zero_term zero_term.
Definition application := NCall 0 [zero_term].
Definition fact_two := NEq (RawInt 32 0) application application.
Definition pair_of_facts := [(fact_one, NERefl); (fact_two, NERefl)].
Definition empty_sum := FarkasSum [].
Definition pair_source := source_locals pair_of_facts empty_sum.
Definition pair_model := checker_locals pair_of_facts empty_sum.

Lemma pair_fits : fits_evid (NELin pair_of_facts empty_sum).
Proof. vm_compute; intuition discriminate. Qed.

Lemma pair_reservation : forall deny,
  wp (source_action (fact_policy deny) 2 ReserveFacts)
    (fun s _ => exists v, collected (fact_policy deny) pair_of_facts empty_sum s v [] 2)
    (fun _ _ => False) (State pair_source 2).
Proof.
  intros deny. pose proof (begin_gather (fact_policy deny) pair_of_facts empty_sum) as Start.
  pose proof Start as [B [_ [_ [_ [_ [[data H] _]]]]]].
  eapply wp_mono; [eapply NativeKernelContainerFailures.simultaneous;
    [exact (reserve_collection _ _ _ _ _ _ _ pair_fits Start)
    |exact (frame_reserve_recorded (fact_policy deny) propositions _ pair_source 2 0 data [] 0
      (RVal (VSize 2)) 2 (element_width _ _) H B eq_refl eq_refl)]| |].
  - intros s r [[_ (es & W & _ & Next & _)] _]. eexists. exact Next.
  - intros s e [_ [[i Result] _]]. destruct deny; discriminate.
Qed.

Lemma pair_copy : forall deny s v xs x,
  collected (fact_policy deny) pair_of_facts empty_sum s v xs 2 ->
  nth_error (statements pair_of_facts) (length xs) = Some x ->
  wp (source_action (fact_policy deny) 2 (CopyFact (length xs)))
    (fun t _ => (exists u, collected (fact_policy deny) pair_of_facts empty_sum t u (xs ++ [x]) 2) /\
      exists j, into_result (fact_policy deny) j (RLoc (proposition_at (length xs))) x = None)
    (fun t e => memory t = memory s /\ next s <= next t /\ exists j,
      into_result (fact_policy deny) j (RLoc (proposition_at (length xs))) x = Some e) s.
Proof.
  intros deny [M n] [V m] xs x All At. pose proof All as [B [_ [Inp [_ [_ [[data H] _]]]]]].
  assert (Len : length xs < 2).
  { change (length xs < length (statements pair_of_facts)). apply nth_error_Some. congruence. }
  destruct (copyable_fact _ _ _ _ pair_fits At) as [Ok Good].
  eapply wp_mono; [eapply NativeKernelContainerFailures.simultaneous;
    [exact (copy_collection _ _ _ _ _ _ _ _ _ pair_fits All At)
    |exact (frame_push_copy_indexed (fact_policy deny) propositions _ M n 0 data xs 2
      _ _ (element_width _ _) H B (read_fact _ _ _ _ _ Inp At) Ok Good)]| |].
  - intros t r [[_ (es & W & _ & Next & _)] [(j & a & _ & _ & Win & Copy) _]].
    rewrite (proj2 (Z.leb_le (Z.of_nat (S (length xs))) (Z.of_nat 2)) ltac:(lia)) in Win. subst a. split; [eexists; exact Next|].
    exists j. exact (proj2 Copy).
  - intros t e [[Same _] [(j & a & _ & _ & Win & Copy) [Time _]]].
    rewrite (proj2 (Z.leb_le (Z.of_nat (S (length xs))) (Z.of_nat 2)) ltac:(lia)) in Win. subst a. split; [exact Same|]. split; [exact Time|].
    exists j. exact (proj2 Copy).
Qed.

Lemma pair_gather : forall deny,
  wp (gather_source (fact_policy deny) 2)
    (fun _ _ => deny = false)
    (fun s e => deny = true /\ e = AllocationFailure /\
      exists v, collected (fact_policy deny) pair_of_facts empty_sum s v [enc_prop fact_one] 2)
    (State pair_source 2).
Proof.
  intros deny. pose proof (begin_gather (fact_policy deny) pair_of_facts empty_sum) as Start.
  eapply range_projection with (fs := pair_of_facts) (k := empty_sum)
    (call := source_action (fact_policy deny) 2); [reflexivity|reflexivity| |].
  - eapply wp_mono; [exact (pair_reservation deny)| |auto].
    intros s r [v [_ [_ [Inp _]]]]. exact Inp.
  - apply wp_chain. eapply wp_mono; [exact (pair_reservation deny)| |intros ? ? []].
    intros s _ [v Live]. apply wp_chain. eapply wp_mono;
      [exact (pair_copy deny s v [] (enc_prop fact_one) Live eq_refl)| |].
    2: intros t e [_ [_ [j Bad]]]; discriminate Bad.
    intros [N i] _ [[u Next] _]. apply wp_chain. eapply wp_mono;
      [exact (pair_copy deny _ u _ (enc_prop fact_two) Next eq_refl)| |].
    + intros t r [_ [j Done]]. apply wp_ret. destruct deny; [discriminate|reflexivity].
    + intros [M n] e [Eq [Time [j Bad]]]. cbn [memory] in Eq. subst M.
      destruct deny; [|discriminate].
      change (Some AllocationFailure = Some e) in Bad. injection Bad as <-.
      split; [reflexivity|]. split; [reflexivity|].
      destruct u as [V m]. exists (State V m).
      eapply after_failed_copy; [exact Next|exact Time|lia].
Qed.

Example both_facts_visible :
  wp (gather_source (fact_policy false) 2)
    (fun s _ => gathered (fact_policy false) pair_of_facts empty_sum 2 pair_model 2 s)
    (fun _ _ => False) (State pair_source 2).
Proof.
  eapply wp_mono; [eapply NativeKernelContainerFailures.simultaneous;
    [exact (pair_gather false)|exact (gather_facts _ _ _ pair_fits)]| |].
  - intros s r [_ Result]. exact Result.
  - intros s e [[Bad _] _]. discriminate.
Qed.

Example second_copy_denied :
  wp (gather_source (fact_policy true) 2) (fun _ _ => False)
    (fun s e => e = AllocationFailure /\
      (exists v, collected (fact_policy true) pair_of_facts empty_sum s v [enc_prop fact_one] 2) /\
      gather_failure (fact_policy true) pair_of_facts empty_sum pair_source 2 pair_model 2 s e)
    (State pair_source 2).
Proof.
  eapply wp_mono; [eapply NativeKernelContainerFailures.simultaneous;
    [exact (pair_gather true)|exact (gather_facts _ _ _ pair_fits)]| |].
  - intros s r [Bad _]. discriminate.
  - intros s e [[_ [Eq Prefix]] Error]. auto.
Qed.

Example missing_fact : forall M, input_proof M pair_of_facts empty_sum ->
  fetch M (proposition_at 2) = None.
Proof.
  intros M Inp. unfold input_proof in Inp. unfold fetch, proposition_at, member, fact_row_at.
  cbn [root]. rewrite Inp. reflexivity.
Qed.
Example empty_input_range : forall E,
  wp (source_view E propositions 0)
    (fun s r => r = RVal (VSpan (at_cell 0) 0 0) /\ reads_range s r [])
    (fun _ _ => False) (State (source_locals [] empty_sum) 2).
Proof.
  intros E. pose proof (frame_empty_holds propositions _ (source_locals [] empty_sum) 0 0
    (element_width E propositions) eq_refl) as H.
  eapply wp_mono; [exact (frame_span_spec E _ _ _ 2 0 _ _ _ H)| |intros ? ? []].
  intros s r [-> ->]. split; [reflexivity|].
  eapply (range_at (source_locals [] empty_sum) 2 0 None (Cell 0 (frame None 0 0)) []); [reflexivity|reflexivity|].
  intros [|i] x N; discriminate.
Qed.
