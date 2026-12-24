(* Runs of the host, computed one step after the other: check publishes a goal,
   refuses another, and passes on the refusal of the allocator; define appends a
   definition, and check publishes under the Context it left. So each ending the
   refinement theorem speaks of is the end of some run, and the history of a
   Context need not be empty. One run comes to a group whose order is picked
   (pick_occurs). The runs computed take the first pick wherever one is taken;
   the call is a start with every sequence of picks, and the path of each of
   them ends as the computed run does (NativeUnrAdequacy.ends_alike). *)
From Stdlib Require Import List ZArith Bool Arith.
From CppL Require Import NativeUnrTarget Syntax Checker Certificate Linear NativeExecution NativeCxxValue NativeCxxPlatform
  NativeCxxMachine NativeCxxRepresentation NativeKernelObjects NativeKernelEncoding NativeKernelRepresentation NativeKernelImageStorage
  NativeKernelSubtractionInputs NativeKernelPublicStack NativeKernelSourceDispatch NativeSourceOctets KernelEntry NativeObligations
  NativeUnrMachine NativeUnrHistory NativeUnrWitness NativeUnrHost NativeUnrCalls NativeUnrClosed.
From CppL Require NativeKernelDefinitionWitnesses.
Import ListNotations.
Local Open Scope nat_scope.

(* The configuration after n steps with the first pick, or the last one. *)
Section Drive.
Variable E : platform.
Variable enter : positive -> list rv -> command.
Variable open : lambda -> list rv -> command.
Fixpoint drive (n : nat) (x : config) : config :=
  match n with
  | O => x
  | S n => match step E enter open 0 x with Some (_, y) => drive n y | None => x end
  end.
Lemma drive_runs : forall n x, exists es, runs E enter open x es (drive n x).
Proof.
  intros n. induction n as [|n IH]; intros x; cbn [drive]; [exists []; constructor|].
  destruct (step E enter open 0 x) as [[e y]|] eqn:S; [|exists []; constructor].
  destruct (IH y) as [es R]. exists (e :: es). exact (Next _ _ _ 0 _ _ _ _ _ S R).
Qed.
(* The number of steps to the first group that is arranged, among the first n. *)
Fixpoint steps_to_pick (n : nat) (x : config) : nat :=
  match x, n with
  | Running (Arrange _) _ _, _ | _, O => O
  | _, S n => match step E enter open 0 x with Some (_, y) => S (steps_to_pick n y) | None => O end
  end.
End Drive.
Definition after_steps (n : nat) (i : invocation) : config :=
  drive (NativeUnrTarget.environment i) (entered captured) (opened captured) n (launched i (symbol i)).
Definition first_pick (i : invocation) : nat :=
  steps_to_pick (NativeUnrTarget.environment i) (entered captured) (opened captured) 2000 (launched i (symbol i)).

(* An ending that meets a test. *)
Definition ends_in (n : nat) (i : invocation) (good : outcome state rv -> bool) : bool :=
  match after_steps n i with Stopped o => good o | _ => false end.
Lemma ends_in_exact : forall n i good, ends_in n i good = true -> exists es o, ending i es o /\ good o = true.
Proof.
  intros n i good H. unfold ends_in in H. destruct (after_steps n i) as [| |o] eqn:A; try discriminate.
  destruct (drive_runs (NativeUnrTarget.environment i) (entered captured) (opened captured) n (launched i (symbol i))) as [es R].
  exists es, o. split; [|exact H]. unfold ending. rewrite <- A. exact R.
Qed.
Definition publishes (v : value) (o : outcome state rv) : bool :=
  match o with Returned _ r => match verdict_of r with Publishes w => NativeCxxOperands.value_same w v | _ => false end | _ => false end.
Definition declines (o : outcome state rv) : bool :=
  match o with Returned _ r => match verdict_of r with Refuses => true | _ => false end | _ => false end.
Definition runs_out (o : outcome state rv) : bool := match o with Raised _ AllocationFailure => true | _ => false end.
Lemma publishes_exact : forall v o, publishes v o = true -> exists t r, o = Returned t r /\ verdict_of r = Publishes v.
Proof.
  intros v [t r|t e| |] H; try discriminate. exists t, r. split; [reflexivity|]. cbn [publishes] in H.
  destruct (verdict_of r); try discriminate. apply NativeCxxOperands.value_same_iff in H. now subst.
Qed.

(* An image is found by laying the objects out one after the other. *)
Lemma imaged : forall c, live_check (next (before c)) (memory (before c)) = true -> check_slots c (memory (before c)) = true ->
  laid_out (machine c) kernel_underlying (stack_objects c (before c)) = true ->
  exists im, check_caller c im (before c) = true.
Proof.
  intros c L S P. apply (laid_out_native _ (low_byte_first c)), image_exact in P as [im R]. exists im.
  unfold check_caller. now rewrite L, S, R.
Qed.

(* A reflexivity, on a platform whose allocator refuses everything or nothing. *)
Definition asks (refuse : bool) (z : Z) : call :=
  Call (example_platform refuse) true 0 (State [] 0) [] None empty_context (goal (reflexivity_call z)) (evidence (reflexivity_call z))
    (limits (reflexivity_call z)) (context_argument (reflexivity_call z)) (goal_argument (reflexivity_call z))
    (evidence_argument (reflexivity_call z)) (limits_argument (reflexivity_call z)).
Lemma asks_begins : forall refuse z, laid_out (example_platform refuse) kernel_underlying (stack_objects (asks refuse z) (State [] 0)) = true ->
  exists im, forall sigma, start source_host source_octets entry_point (before_call (Check (asks refuse z) im) sigma).
Proof.
  intros refuse z P. destruct (imaged (asks refuse z) eq_refl) as [im Image];
    [apply slots_are_reads; repeat split; intro d; reflexivity | exact P|].
  exists im. intros sigma. refine (may_begin (Check (asks refuse z) im) sigma (conj Image _) (Empty captured)). split; intro d; reflexivity.
Qed.

Theorem publication_occurs : exists c im es t r,
  (forall sigma, start source_host source_octets entry_point (before_call (Check c im) sigma)) /\
  ending (Check c im) es (Returned t r) /\ verdict_of r = Publishes (enc_prop (goal c)).
Proof.
  destruct (asks_begins false 0) as [im B]; [vm_compute; reflexivity|]. exists (asks false 0), im.
  assert (H : ends_in 600 (Check (asks false 0) im) (publishes (enc_prop (goal (asks false 0)))) = true) by (vm_compute; reflexivity).
  destruct (ends_in_exact _ _ _ H) as (es & o & R & G). apply publishes_exact in G as (t & r & -> & V).
  exists es, t, r. exact (conj B (conj R V)).
Qed.
Theorem refusal_occurs : exists c im es t r,
  (forall sigma, start source_host source_octets entry_point (before_call (Check c im) sigma)) /\
  ending (Check c im) es (Returned t r) /\ verdict_of r = Refuses.
Proof.
  destruct (asks_begins false 1) as [im B]; [vm_compute; reflexivity|]. exists (asks false 1), im.
  assert (H : ends_in 900 (Check (asks false 1) im) declines = true) by (vm_compute; reflexivity).
  destruct (ends_in_exact _ _ _ H) as (es & o & R & G). destruct o as [t r|t e| |]; try discriminate G.
  exists es, t, r. split; [exact B|]. split; [exact R|]. unfold declines in G. destruct (verdict_of r); try discriminate G. reflexivity.
Qed.
Theorem exhaustion_occurs : exists c im es t,
  (forall sigma, start source_host source_octets entry_point (before_call (Check c im) sigma)) /\
  ending (Check c im) es (Raised t AllocationFailure).
Proof.
  destruct (asks_begins true 1) as [im B]; [vm_compute; reflexivity|]. exists (asks true 1), im.
  assert (H : ends_in 900 (Check (asks true 1) im) runs_out = true) by (vm_compute; reflexivity).
  destruct (ends_in_exact _ _ _ H) as (es & o & R & G). destruct o as [t r|t e| |]; try discriminate G.
  destruct e; try discriminate G. exists es, t. exact (conj B R).
Qed.

(* A goal with a primitive in it, 1 + 2 = 3. Where the operands of the
   primitive are handed on, one of them moved from, the order is the pick's: a
   transition of the run takes one, and the run publishes the goal. *)
Definition sum_is_three : prop := PEq (TInt 8 false) (Prim AddWrap 8 false [Lit 8 false 1; Lit 8 false 2]) (Lit 8 false 3).
Definition asks_sum : call :=
  Call plain_platform true 0 (State [] 0) [] None empty_context (native_of_prop sum_is_three) NERefl declared_limits
    (RVal (enc_context [] None)) (RVal (enc_of_prop sum_is_three)) (RVal (enc_evid NERefl)) (RVal (enc_limits declared_limits)).
Theorem pick_occurs : exists c im es k K s fs t r,
  (forall sigma, start source_host source_octets entry_point (before_call (Check c im) sigma)) /\
  runs (NativeUnrTarget.environment (Check c im)) (entered captured) (opened captured) (launched (Check c im) entry_point) es
    (Running (Arrange k) K s) /\
  runs (NativeUnrTarget.environment (Check c im)) (entered captured) (opened captured) (Running (Arrange k) K s) fs
    (Stopped (Returned t r)) /\
  verdict_of r = Publishes (enc_prop (goal c)).
Proof.
  destruct (imaged asks_sum eq_refl) as [im Image];
    [apply slots_are_reads; repeat split; intro d; reflexivity | vm_compute; reflexivity|].
  set (i := Check asks_sum im). set (n := first_pick i).
  assert (P : match after_steps n i with Running (Arrange _) _ _ => true | _ => false end = true) by (vm_compute; reflexivity).
  assert (H : match drive (NativeUnrTarget.environment i) (entered captured) (opened captured) 700 (after_steps n i) with
              | Stopped o => publishes (enc_prop (goal asks_sum)) o | _ => false end = true) by (vm_compute; reflexivity).
  destruct (drive_runs (NativeUnrTarget.environment i) (entered captured) (opened captured) n (launched i (symbol i))) as [es R].
  fold (after_steps n i) in R. destruct (after_steps n i) as [c K s|e K s|o]; try discriminate P.
  destruct c; try discriminate P.
  destruct (drive_runs (NativeUnrTarget.environment i) (entered captured) (opened captured) 700 (Running (Arrange k) K s)) as [fs F].
  destruct (drive (NativeUnrTarget.environment i) (entered captured) (opened captured) 700 (Running (Arrange k) K s)) as [| |o];
    try discriminate H.
  apply publishes_exact in H as (t & r & -> & V). exists asks_sum, im, es, k, K, s, fs, t, r.
  split; [|exact (conj R (conj F V))].
  intros sigma. refine (may_begin i sigma (conj Image _) (Empty captured)). split; intro d; reflexivity.
Qed.

(* define on a Context without definitions, given one of the constant five, and
   then a check of five() = 5 under that Context, passed by reference. *)
Definition five_stored : state :=
  match after_steps 400 (Define offer) with Stopped (Returned t _) => t | _ => State [] 0 end.
Definition five_token : option nat :=
  match fetch (memory five_stored) (context_place offer) with Some (VObj _ [_; (_, VShared token)]) => token | _ => None end.
Definition five_is_five : prop := PEq (TInt 8 false) (Syntax.Call 0 []) (Lit 8 false 5).
Definition asks_five : call :=
  Call plain_platform true 0 five_stored [NativeKernelDefinitionWitnesses.five] five_token NativeKernelDefinitionWitnesses.five_context
    (native_of_prop five_is_five) NERefl declared_limits (RLoc (context_place offer)) (RVal (enc_of_prop five_is_five))
    (RVal (enc_evid NERefl)) (RVal (enc_limits declared_limits)).
Theorem definition_used : exists im es r fs t s,
  (forall sigma, start source_host source_octets define_point (before_call (Define offer) sigma)) /\
  ending (Define offer) es (Returned (before asks_five) r) /\
  (forall sigma, start source_host source_octets entry_point (before_call (Check asks_five im) sigma)) /\
  ending (Check asks_five im) fs (Returned t s) /\ verdict_of s = Publishes (enc_of_prop five_is_five).
Proof.
  destruct (imaged asks_five) as [im Image]; [vm_compute; reflexivity | vm_compute; reflexivity | vm_compute; reflexivity|].
  assert (D : exists es r, ending (Define offer) es (Returned five_stored r)).
  { destruct (drive_runs (NativeUnrTarget.environment (Define offer)) (entered captured) (opened captured) 400
      (launched (Define offer) (symbol (Define offer)))) as [es R].
    destruct (after_steps 400 (Define offer)) as [| |[t r|t e| |]] eqn:A; try (vm_compute in A; discriminate A).
    exists es, r. unfold ending, five_stored. rewrite A. unfold after_steps in A. rewrite A in R. exact R. }
  destruct D as (es & r & D).
  assert (M : made captured (enc_context [NativeKernelDefinitionWitnesses.five] five_token)).
  { apply (Defined captured offer define_point es (Returned five_stored r) five_stored _ (Empty captured) offer_owed
      (entries_found (Define offer)) D eq_refl). vm_compute. reflexivity. }
  assert (H : ends_in 1500 (Check asks_five im) (publishes (enc_of_prop five_is_five)) = true) by (vm_compute; reflexivity).
  destruct (ends_in_exact _ _ _ H) as (fs & o & R & G). apply publishes_exact in G as (t & s & -> & V).
  exists im, es, r, fs, t, s. split; [intros sigma; exact (may_begin (Define offer) sigma offer_owed (Empty captured))|].
  split; [exact D|].
  split; [intros sigma; exact (may_begin (Check asks_five im) sigma (conj Image NativeKernelDefinitionWitnesses.five_context_is) M)|].
  exact (conj R V).
Qed.
