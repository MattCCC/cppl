(* Runs of the host, computed one step after the other: check publishes a goal,
   refuses another, and passes on the refusal of the allocator; define appends a
   definition, and check publishes under the Context it left. So each ending the
   refinement theorem speaks of is the end of some run, and the history of a
   Context need not be empty. One run comes to a group whose order is picked
   (pick_occurs). The runs computed take the first pick wherever one is taken;
   the call is a start with every sequence of picks, and the path of each of
   them ends as the computed run does (NativeUnrAdequacy.ends_alike).

   So of calls with a gap (RFC 0069): check refuses one in the goal and one in
   the evidence (gap_in_goal_refused, gap_in_evidence_refused), define one in
   the body, and the next call on the store it left appends a definition
   (refused_then_defined). *)
From Stdlib Require Import List String ZArith Bool Arith.
From CppL Require Import NativeUnrTarget Syntax Checker Certificate Linear NativeExecution NativeCxxValue NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxRepresentation NativeKernelObjects NativeKernelEncoding NativeKernelRepresentation
  NativeKernelImageStorage NativeKernelArgumentImage NativeKernelArgumentOwners NativeKernelSubtractionInputs NativeKernelPublicStack
  NativeKernelSourceDispatch NativeSourceOctets KernelEntry NativeObligations NativeKernelOpenObjects NativeKernelOpenRefusal
  NativeKernelOpenDefinitionRefusal NativeKernelOpenCaller NativeUnrMachine NativeUnrCompose NativeUnrHistory NativeUnrWitness NativeUnrHost
  NativeUnrCalls NativeUnrClosed NativeUnrChoices.
From CppL Require NativeKernelDefinitionWitnesses NativeTypeAdmission.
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

(* A reflexivity, on some platform: one whose allocator refuses everything or
   nothing (example_platform), or one that has nothing left from a count n of
   its clock on. *)
Definition asks (E : platform) (z : Z) : call :=
  Call E true 0 (State [] 0) [] None empty_context (goal (reflexivity_call z)) (evidence (reflexivity_call z))
    (limits (reflexivity_call z)) (context_argument (reflexivity_call z)) (goal_argument (reflexivity_call z))
    (evidence_argument (reflexivity_call z)) (limits_argument (reflexivity_call z)).
Definition spent_from (n : nat) : platform := answering plain_platform (turn plain_platform) (fun op _ _ => Nat.leb n op).
Lemma asks_begins : forall E z, laid_out E kernel_underlying (stack_objects (asks E z) (State [] 0)) = true ->
  exists im, forall sigma, start source_host source_octets entry_point (before_call (Check (asks E z) im) sigma).
Proof.
  intros E z P. destruct (imaged (asks E z) eq_refl) as [im Image];
    [apply slots_are_reads; repeat split; intro d; reflexivity | exact P|].
  exists im. intros sigma. refine (may_begin (Check (asks E z) im) sigma (conj Image _) (Empty captured)). split; intro d; reflexivity.
Qed.

Theorem publication_occurs : exists c im es t r,
  (forall sigma, start source_host source_octets entry_point (before_call (Check c im) sigma)) /\
  ending (Check c im) es (Returned t r) /\ verdict_of r = Publishes (enc_prop (goal c)).
Proof.
  destruct (asks_begins plain_platform 0) as [im B]; [vm_compute; reflexivity|]. exists (asks plain_platform 0), im.
  assert (H : ends_in 800 (Check (asks plain_platform 0) im) (publishes (enc_prop (goal (asks plain_platform 0)))) = true) by (vm_compute; reflexivity).
  destruct (ends_in_exact _ _ _ H) as (es & o & R & G). apply publishes_exact in G as (t & r & -> & V).
  exists es, t, r. exact (conj B (conj R V)).
Qed.
Theorem refusal_occurs : exists c im es t r,
  (forall sigma, start source_host source_octets entry_point (before_call (Check c im) sigma)) /\
  ending (Check c im) es (Returned t r) /\ verdict_of r = Refuses.
Proof.
  destruct (asks_begins plain_platform 1) as [im B]; [vm_compute; reflexivity|]. exists (asks plain_platform 1), im.
  assert (H : ends_in 1000 (Check (asks plain_platform 1) im) declines = true) by (vm_compute; reflexivity).
  destruct (ends_in_exact _ _ _ H) as (es & o & R & G). destruct o as [t r|t e| |]; try discriminate G.
  exists es, t, r. split; [exact B|]. split; [exact R|]. unfold declines in G. destruct (verdict_of r); try discriminate G. reflexivity.
Qed.
Theorem exhaustion_occurs : exists c im es t,
  (forall sigma, start source_host source_octets entry_point (before_call (Check c im) sigma)) /\
  ending (Check c im) es (Raised t AllocationFailure).
Proof.
  destruct (asks_begins (example_platform true) 1) as [im B]; [vm_compute; reflexivity|]. exists (asks (example_platform true) 1), im.
  assert (H : ends_in 1000 (Check (asks (example_platform true) 1) im) runs_out = true) by (vm_compute; reflexivity).
  destruct (ends_in_exact _ _ _ H) as (es & o & R & G). destruct o as [t r|t e| |]; try discriminate G.
  destruct e; try discriminate G. exists es, t. exact (conj B R).
Qed.

(* The primitive call used for the nesting and marking witnesses. *)
Definition sum_is_three : prop := PEq (TInt 8 false) (Prim AddWrap 8 false [Lit 8 false 1; Lit 8 false 2]) (Lit 8 false 3).
Definition asks_sum : call :=
  Call plain_platform true 0 (State [] 0) [] None empty_context (native_of_prop sum_is_three) NERefl declared_limits
    (RVal (enc_context [] None)) (RVal (enc_of_prop sum_is_three)) (RVal (enc_evid NERefl)) (RVal (enc_limits declared_limits)).

(* In the proof of forall x : uint8, x = x by linear arithmetic, registering
   x in variables_ evaluates std::move(key) and index in the order of the
   pick. Each strict inequality x < x is refuted by its own row, after the
   two bounds on x. *)
Definition variable_equation : prop := PAll (TInt 8 false) (PEq (TInt 8 false) (Var 0) (Var 0)).
Definition by_cases : native_evid :=
  let no := FarkasSum [(2, 1%Z)] in
  NEAllI (NativeTypeAdmission.encode_native_type (TInt 8 false)) (NELin [] (DisjunctionCases 0 no no)).
Definition asks_variable : call :=
  Call plain_platform true 0 (State [] 0) [] None empty_context (native_of_prop variable_equation) by_cases declared_limits
    (RVal (enc_context [] None)) (RVal (enc_of_prop variable_equation)) (RVal (enc_evid by_cases)) (RVal (enc_limits declared_limits)).
Theorem pick_occurs : exists c im es k K s fs t r,
  (forall sigma, start source_host source_octets entry_point (before_call (Check c im) sigma)) /\
  runs (NativeUnrTarget.environment (Check c im)) (entered captured) (opened captured) (launched (Check c im) entry_point) es
    (Running (Arrange k) K s) /\
  runs (NativeUnrTarget.environment (Check c im)) (entered captured) (opened captured) (Running (Arrange k) K s) fs
    (Stopped (Returned t r)) /\
  verdict_of r = Publishes (enc_prop (goal c)).
Proof.
  destruct (imaged asks_variable eq_refl) as [im Image];
    [apply slots_are_reads; repeat split; intro d; reflexivity | vm_compute; reflexivity|].
  set (i := Check asks_variable im). set (n := first_pick i).
  assert (P : match after_steps n i with Running (Arrange _) _ _ => true | _ => false end = true) by (vm_compute; reflexivity).
  assert (H : match drive (NativeUnrTarget.environment i) (entered captured) (opened captured) 4500 (after_steps n i) with
              | Stopped o => publishes (enc_prop (goal asks_variable)) o | _ => false end = true) by (vm_compute; reflexivity).
  destruct (drive_runs (NativeUnrTarget.environment i) (entered captured) (opened captured) n (launched i (symbol i))) as [es R].
  clearbody n. fold (after_steps n i) in R. destruct (after_steps n i) as [c K s|e K s|o]; try discriminate P.
  destruct c; try discriminate P.
  destruct (drive_runs (NativeUnrTarget.environment i) (entered captured) (opened captured) 4500 (Running (Arrange k) K s)) as [fs F].
  destruct (drive (NativeUnrTarget.environment i) (entered captured) (opened captured) 4500 (Running (Arrange k) K s)) as [| |o];
    try discriminate H.
  apply publishes_exact in H as (t & r & -> & V). exists asks_variable, im, es, k, K, s, fs, t, r.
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

(* ------------------------------------------------------------------------ *)
(* Calls with a gap.                                                         *)

Lemma open_imaged : forall c, live_check (next (open_before c)) (memory (open_before c)) = true ->
  open_slots c (memory (open_before c)) = true ->
  laid_out (open_machine c) kernel_underlying (owners_of (memory (open_before c)) (open_arguments c)) = true ->
  exists im, open_caller c im (open_before c) = true.
Proof.
  intros c L S P. apply (laid_out_native _ (open_low_byte_first c)), image_exact in P as [im R]. exists im.
  unfold open_caller. now rewrite L, S, R.
Qed.
Lemma gap_begins : forall P e, open_slots (plain_open_call P e) [] = true ->
  laid_out plain_platform kernel_underlying (owners_of [] (open_arguments (plain_open_call P e))) = true -> has_gap (plain_open_call P e) ->
  exists im, forall sigma, start source_host source_octets entry_point (before_call (CheckGap (plain_open_call P e) im) sigma).
Proof.
  intros P e S L Gap. destruct (open_imaged (plain_open_call P e) eq_refl S L) as [im Image]. exists im. intros sigma.
  refine (may_begin (CheckGap (plain_open_call P e) im) sigma (conj Image (conj Gap _)) (Empty captured)). split; intro d; reflexivity.
Qed.

(* A goal that is a conjunction with an empty left Box, and an evidence that is
   the introduction of one with an empty right Box. The rest is whole. *)
Definition gap_in_goal : open_call := plain_open_call (AnyAnd None (Some AnyFalse)) AnyRefl.
Definition gap_in_evidence : open_call := plain_open_call AnyFalse (AnyAndI (Some AnyRefl) None).
Theorem gap_in_goal_refused : walk_prop (open_goal gap_in_goal) = false /\ walk_evid (open_evidence gap_in_goal) = true /\
  exists im es t r,
    (forall sigma, start source_host source_octets entry_point (before_call (CheckGap gap_in_goal im) sigma)) /\
    ending (CheckGap gap_in_goal im) es (Returned t r) /\ verdict_of r = Refuses.
Proof.
  split; [reflexivity|]. split; [reflexivity|].
  destruct (gap_begins (AnyAnd None (Some AnyFalse)) AnyRefl) as [im B]; [vm_compute; reflexivity | vm_compute; reflexivity | left; reflexivity|].
  assert (H : ends_in 200 (CheckGap gap_in_goal im) declines = true) by (vm_compute; reflexivity).
  destruct (ends_in_exact _ _ _ H) as (es & o & R & G). destruct o as [t r|t e| |]; try discriminate G.
  exists im, es, t, r. split; [exact B|]. split; [exact R|]. unfold declines in G. destruct (verdict_of r); try discriminate G. reflexivity.
Qed.
Theorem gap_in_evidence_refused : walk_prop (open_goal gap_in_evidence) = true /\ walk_evid (open_evidence gap_in_evidence) = false /\
  exists im es t r,
    (forall sigma, start source_host source_octets entry_point (before_call (CheckGap gap_in_evidence im) sigma)) /\
    ending (CheckGap gap_in_evidence im) es (Returned t r) /\ verdict_of r = Refuses.
Proof.
  split; [reflexivity|]. split; [reflexivity|].
  destruct (gap_begins AnyFalse (AnyAndI (Some AnyRefl) None)) as [im B]; [vm_compute; reflexivity | vm_compute; reflexivity | right; reflexivity|].
  assert (H : ends_in 200 (CheckGap gap_in_evidence im) declines = true) by (vm_compute; reflexivity).
  destruct (ends_in_exact _ _ _ H) as (es & o & R & G). destruct o as [t r|t e| |]; try discriminate G.
  exists im, es, t, r. split; [exact B|]. split; [exact R|]. unfold declines in G. destruct (verdict_of r); try discriminate G. reflexivity.
Qed.

(* The store in which a call ends that returns within n steps. *)
Definition store_after (n : nat) (i : invocation) : state :=
  match after_steps n i with Stopped (Returned t _) => t | _ => State [] 0 end.
Lemma store_after_ends : forall n i, ends_in n i (fun o => match o with Returned _ _ => true | _ => false end) = true ->
  exists es r, ending i es (Returned (store_after n i) r).
Proof.
  intros n i H. unfold ends_in in H.
  destruct (drive_runs (NativeUnrTarget.environment i) (entered captured) (opened captured) n (launched i (symbol i))) as [es R].
  change (drive (NativeUnrTarget.environment i) (entered captured) (opened captured) n (launched i (symbol i))) with (after_steps n i) in R.
  unfold store_after. destruct (after_steps n i) as [| |[t r|t e| |]]; try discriminate H.
  exists es, r. exact R.
Qed.
(* A Context in a cell of the caller and a Definition handed over as a
   temporary lie in memory one after the other. *)
Lemma offered_image : forall E low M cell g ctx v, lookup cell M = Some (Cell g ctx) -> laid_out E kernel_underlying [ctx; v] = true ->
  exists owners im, read_image E low kernel_underlying owners im = true /\
    exposes M owners (RLoc (Place cell None [])) ctx /\ exposes M owners (RVal v) v.
Proof.
  intros E low M cell g ctx v L P. exists [ctx; v]. apply (laid_out_native _ low), image_exact in P as [im R]. exists im.
  split; [exact R|]. split; [|split; [reflexivity | right; left; reflexivity]].
  exists (Cell g ctx), [], [], ctx. split; [exact L|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [left; reflexivity | reflexivity].
Qed.

(* The history of a Context with a refusal in it. It is made without
   definitions. The first call of define is given a Definition of five whose
   body has no kind, and is refused; the second, on the store the first left
   and so on a Context that the first has given back, a whole one, and appends
   it. *)
Definition bodiless : open_extension := plain_open_extension (AnyDefinition 0 "five" [] byte_type NoTerm).
Definition offer_after : extension :=
  Extension plain_platform true 0 (store_after 200 (DefineGap bodiless)) 0 [] [] None 0 "five" []
    (NativeTypeAdmission.encode_native_type NativeKernelDefinitionWitnesses.byte) (native_of_term (Lit 8 false 5))
    (RVal NativeKernelDefinitionWitnesses.five_object).
Theorem refused_then_defined : definition_has_gap bodiless /\ exists es e fs t s token,
  (forall sigma, start source_host source_octets define_point (before_call (DefineGap bodiless) sigma)) /\
  ending (DefineGap bodiless) es (Returned (store_before offer_after) (RVal (VExp RUnit (RClass C_CoreError) false e))) /\
  (forall sigma, start source_host source_octets define_point (before_call (Define offer_after) sigma)) /\
  ending (Define offer_after) fs (Returned t s) /\
  fetch (memory t) (context_place offer_after) = Some (enc_context [NativeKernelDefinitionWitnesses.five] (Some token)).
Proof.
  split; [reflexivity|].
  assert (Ready : open_extendable bodiless) by (apply plain_open_extendable; vm_compute; reflexivity).
  assert (O : owed (DefineGap bodiless)).
  { split; [exact (proj1 Ready)|]. split; [reflexivity|]. split; [intros p E; discriminate E|].
    apply (offered_image plain_platform true _ 0 0); [reflexivity | vm_compute; reflexivity]. }
  destruct (store_after_ends 200 (DefineGap bodiless)) as (es & r & D); [vm_compute; reflexivity|].
  destruct (define_gap_ends bodiless Ready eq_refl) as (o & Ends).
  destruct (leads_ends _ _ _ _ _ _ Ends _ _ D) as [<- [[[[e ->] [_ Same]] _] _]].
  change (store_after 200 (DefineGap bodiless)) with (store_before offer_after) in *.
  assert (M : made captured (context_before offer_after))
    by exact (Refused captured bodiless define_point es _ _ _ (Empty captured) O (entries_found (DefineGap bodiless)) D eq_refl Same).
  assert (O' : owed (Define offer_after)).
  { split; [|split; [intros p E; discriminate E|]].
    - assert (S : memory (store_before offer_after) = [(0, Cell 0 (enc_context [] None))]) by (vm_compute; reflexivity).
      assert (P : Nat.ltb 0 (next (store_before offer_after)) = true) by (vm_compute; reflexivity). apply Nat.ltb_lt in P.
      rewrite S. intros a c H. destruct a as [|a]; [exact P | discriminate H].
    - apply (offered_image plain_platform true _ 0 0); vm_compute; reflexivity. }
  destruct (store_after_ends 400 (Define offer_after)) as (fs & s & F); [vm_compute; reflexivity|].
  exists es, e, fs, (store_after 400 (Define offer_after)), s.
  exists (match fetch (memory (store_after 400 (Define offer_after))) (context_place offer_after) with
          | Some (VObj _ [_; (_, VShared (Some token))]) => token | _ => 0 end).
  split; [intros sigma; exact (may_begin (DefineGap bodiless) sigma O (Empty captured))|]. split; [exact D|].
  split; [intros sigma; exact (may_begin (Define offer_after) sigma O' M)|]. split; [exact F|]. vm_compute. reflexivity.
Qed.
