(* Supply the ghosts of an integrated start from the physical arguments.
   The Context can be the one left by any earlier concrete call. *)
From Stdlib Require Import List ZArith Bool Arith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeCxxLogic NativeCxxRepresentation NativeKernelEncoding NativeKernelRepresentation
  NativeKernelArgumentOwners NativeKernelArgumentImage NativeKernelCallerLifetime NativeKernelObjectMatch NativeKernelImageStorage
  NativeKernelPublicStack NativeKernelSourceDispatch NativeSourceOctets KernelEntry NativeObligations
  NativeKernelOpenObjects NativeKernelOpenRefusal NativeKernelOpenDefinitionRefusal NativeKernelOpenCaller
  NativeKernelAdmittedContexts NativeUnrTarget NativeUnrHistory NativeUnrScope NativeUnrHost
  NativeUnrCompose NativeUnrContexts NativeUnrClosed NativeUnrEveryPlatform NativeUnrAnswering
  NativeUnrKernelMembers NativeUnrBufferEndpoint NativeUnrBufferExecution NativeUnrIntegrated
  NativeUnrIntegratedContinuation NativeUnrIntegratedPolicy NativeUnrIntegratedExecution NativeUnrIntegratedMerge
  NativeUnrIntegratedPublication.
From CppL Require NativeUnrAcceptanceAssignment NativeUnrContextAssignment NativeUnrContextLifetime
  NativeUnrIntegratedLimits NativeUnrRevisionHistory.
From CppL Require Import NativeKernelLent NativeKernelLentPlaces NativeKernelLentDefine
  NativeKernelOwnerStorage NativeKernelOpenDefinition NativeUnrIntegratedPlace.
From CppL Require NativeUnrLent NativeUnrInPlaceHost NativeUnrReturnCopies NativeUnrPublishedHeap
  NativeUnrInputBoxes NativeUnrTableLogic NativeUnrDefinitionParameter NativeUnrBufferMachine NativeUnrTableNames.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.
Local Abbreviation real := (made_plainly point stepP exitP initial fit).
Local Abbreviation launch i sigma pi := (Calling point i sigma pi).

Local Lemma physical_history : forall v, real v -> made captured v.
Proof.
  intros v Past. apply source_history.
  destruct Past as [|x sigma es y o t v Prev O Fit Run End Store Get
                     |x sigma es y o t v Prev O Fit Run End Store Get]; [constructor| |].
  - destruct (buffer_starts (Define x) sigma O Fit Prev)
      as (pi & _ & i & r & l & _ & _ & _ & _ & Before & Label & Eq).
    injection Eq as <- <- <-. econstructor 2; eassumption.
  - destruct (buffer_starts (DefineGap x) sigma O Fit Prev)
      as (pi & _ & i & r & l & _ & _ & _ & _ & Before & Label & Eq).
    injection Eq as <- <- <-. econstructor 3; eassumption.
Qed.

(* The physical caller gives a single Definition, whole or otherwise.
   Its storage may be the receiver's own storage, even when the private
   field was renamed by a previous call. *)
Definition all_locations prior := forall x g f owners,
  let y := whole_extension x in let p := reached_by y g in
  let s := open_store x in let v := open_context_before x in
  let arg := open_definition_argument x in let w := enc_any_definition (open_given x) in
  fit (open_host x) -> real v -> below (next s) (memory s) ->
  fetch (memory s) p = Some (under f v) -> f <> F_revision ->
  check_read (memory s) arg w = true ->
  (forall q, arg = RMove q -> root q = root p ->
    forall rest, NativeCxxValue.path q <> NativeCxxValue.path p ++ rest) ->
  native (open_host x) (open_host_low_byte_first x) kernel_underlying (v :: owners) ->
  (exists q rest, arg = RLoc q /\ root q = root p /\
     NativeCxxValue.path q = NativeCxxValue.path p ++ rest) \/
    exposes (memory s) owners arg w ->
  if walk_definition (open_given x) then whole_place_result prior y g f
  else gap_place_result prior (open_host x) (open_host_low_byte_first x) (open_host_depth x)
    s p f (open_held x) (open_held_revision x) arg (open_given x).

Local Lemma locations : forall prior, all_locations prior.
Proof.
  intros prior x g f owners y p s v arg w Fit Made Low At Name Read Out Layout Given.
  apply check_read_exact in Read.
  assert (Ap : forall q, arg = RMove q -> apart q p).
  { intros q Move Root. split; [exact (Out q Move Root)|]. intros rest Eq.
    assert (F : fetch (memory s) q = Some w).
    { apply argument_reads. right. now rewrite Move in Read. }
    pose proof (path_read _ _ _ _ _ _ F At (eq_sym Root) Eq) as Sub.
    pose proof (even_path _ _ _ _ Sub (any_given_even (open_given x))) as Bad. discriminate Bad. }
  destruct (walk_definition (open_given x)) eqn:Whole.
  2: { exact (gap_in_cell prior _ _ _ _ _ _ _ _ _ _ owners Low At Name Read Ap Whole Layout Given Fit Made). }
  assert (Pass : w = given_definition y) by exact (walked_definition _ Whole).
  assert (Object : native (open_host x) (open_host_low_byte_first x) kernel_underlying [w]).
  { destruct Given as [(q & rest & Q & Root & Path)|Other].
    - rewrite Q in Read.
      pose proof (path_read _ _ _ _ _ _ At (argument_reads _ _ _ (or_introl Read)) Root Path) as Sub.
      destruct rest as [|st rest]; [discriminate Sub|].
      pose proof (context_named y _ Name) as K.
      exact (native_path _ _ _ _ v _ _ Layout (or_introl eq_refl)
        (renamed_reads _ _ _ _ _ _ K (kept_first _ _ K) Sub)).
    - destruct (NativeUnrInPlaceHost.storage_beside _ _ _ s _ _ _ _ s arg Layout Other Read) as [Pair Both].
      exact (exposed_native _ _ _ _ _ _ _ Pair Both). }
  assert (Ready : lendable y g f).
  { split; [exact Low|]. split; [exact At|]. split.
    - exact (built_admitted _ (from_ancestry source_host entered_from_callers simulated _ _
        (NativeUnrClosed.made_history _ (physical_history _ Made) (open_held x) (open_held_revision x) eq_refl))).
    - rewrite <- Pass. split; [exact Read|]. split; [exact Ap|]. split; [|exact Object].
      exact (native_path _ _ _ _ v [] v Layout (or_introl eq_refl) eq_refl). }
  refine (define_in_cell prior _ _ _ owners Ready Name Layout _ Fit Made).
  destruct Given as [(q & rest & Eq & Root & Path)|Other].
  - left. change (NativeUnrLent.of_the_context y arg). rewrite Eq. split; [exact Root|now exists rest].
  - right. now rewrite <- Pass.
Qed.

(* The logical Context recovered from the classified entry really is
   the value at the original argument, including a moved receiver. *)
Local Lemma first_argument : forall i r args, owed i -> arguments i = r :: args ->
  argument_value (memory (store_at i)) r = Some (context_given i).
Proof.
  intros [c im|x|c im|x] r args O Eq; injection Eq as <- <-.
  - destruct O as [Image _]. unfold check_caller, check_slots in Image.
    rewrite !andb_true_iff in Image. apply exact_argument. tauto.
  - destruct O as (_ & _ & owners & im & _ & Context & _). exact (borrow_fetch _ _ _ _ Context).
  - destruct O as [Image _]. unfold open_caller, open_slots in Image.
    rewrite !andb_true_iff in Image. apply exact_argument. tauto.
  - destruct O as (_ & _ & _ & owners & im & _ & Context & _). exact (borrow_fetch _ _ _ _ Context).
Qed.

(* The object left by check, define or their unwinding is the source
   of both forms of named return. Use the last physical client store,
   including the caller's slot for a temporary. *)
Module P := NativeUnrPublishedHeap.
Definition return_at_exit prior i b es o t w :=
  exists result fs E picks own h, o = P.observed t result /\
    es = fs ++ [P.last_action result] /\
    NativeUnrTarget.path (integrated prior) b fs (Within point (P.leaving E picks own h result)) /\
    t = NativeUnrBufferMachine.client h /\ NativeUnrTableNames.numbered h /\
    (forall a cell, In (a,cell) (memory t) -> own a = false) /\
    NativeUnrInputBoxes.inputs i h /\ P.transfers prior i t result h /\
    NativeUnrAcceptanceAssignment.on_exit i t result h /\
    after_call (store_at i) (arguments i) o t prior /\
    (forall x, i = Define x -> o = Returned t NativeUnrPublicationHistory.success ->
       stored_publications (NativeUnrImportedHistory.imported x prior) None t /\
       after_copies t (context_place x)) /\
    (symbol i = entry_point ->
       reserved_programs t (saved_inputs (store_at i) (arguments i) o prior)) /\
    let loc := NativeUnrInputBoxes.located t (P.receiver i) in
    let d := NativeUnrTableLogic.with_client (fst loc) h in
    (exists ds rev, w = enc_context ds rev /\ P.context_operations (fst loc) d (snd loc) ds rev /\
       NativeUnrContextAssignment.destinations d (snd loc) ds rev /\
       NativeUnrContextLifetime.temporary d (snd loc) ds rev) /\
    let q := NativeUnrTableLibrary.spot_place (NativeUnrDefinitionParameter.local_view (snd loc)) in
    NativeUnrReturnCopies.physical_copy d q (RClass C_Context) w w []
      (fun _ u cells => u = w /\ cells = []) (NativeUnrReturnCopies.recorded (NativeUnrBufferMachine.client d) w) /\
    NativeUnrReturnCopies.const_return d q (RClass C_Context) w w [] (fun _ u cells => u = w /\ cells = []).

Definition covers prior f E s r args v :=
  exists i, arguments i = r :: args /\ store_at i = s /\ environment i = E /\ context_given i = v /\
    forall sigma, exists pi, let G := integrated prior in let b := launch i sigma pi in
      let j := answered i pi in
      start G source_octets f b /\ observe_arguments G b = Some j /\
      refuses (environment j) = refuses (allocator E) /\ turn (environment j) = turn E /\
      represented j /\ completes G j b /\ NativeUnrIntegratedLimits.capacity prior f i sigma pi /\
      first_check prior j b /\ recorded_checks prior j b /\ mixed_session prior j b /\
      (forall P rho K own h, sorted_inputs prior i sigma pi P rho K own h) /\
      forall es u, NativeUnrTarget.path G b es u ->
        finished prior f i sigma pi es u /\
        forall o, observe_exit G u = Some o ->
          exists t w, NativeUnrHistory.final_store o = Some t /\ retained j t = Some w /\ real w /\
            return_at_exit prior j b es o t w.

Local Lemma enter : forall prior f E s r args v i,
  fit E -> real v -> argument_value (memory s) r = Some v ->
  start source_host source_octets f (before_call i (fun _ => 0)) ->
  arguments i = r :: args -> store_at i = s -> environment i = E ->
  covers prior f E s r args v.
Proof.
  intros prior f E s r args v i Fit Past Read Start Args Store Platform.
  destruct (beginnings _ _ Start) as (a & sigma & Eq & -> & O & _).
  injection Eq as _ <- <-. subst s E.
  rewrite (first_argument _ _ _ O Args) in Read. injection Read as <-.
  exists i. split; [exact Args|]. split; [reflexivity|]. split; [reflexivity|].
  split; [reflexivity|]. intros picks.
  destruct (starts prior i picks O Fit Past) as [label Begin].
  destruct (allocator_label prior _ _ _ _ Begin) as (S & _ & Same & Turn & _).
  set (pi := fixed_by (allocator (environment i)) label).
  exists pi. cbv zeta.
  destruct (execute prior) as [M Done].
  assert (Pub : symbol i = entry_point \/ symbol i = define_point)
    by (destruct i; first [now left|now right]).
  destruct (proj2 (proj1 M _ Pub) _ S) as (j & A & _ & Rep & C).
  change (Some (answered i pi) = Some j) in A. injection A as <-.
  split; [exact S|]. split; [reflexivity|]. split; [exact Same|]. split; [exact Turn|].
  split; [exact Rep|]. split; [exact C|]. split.
  { exact (NativeUnrIntegratedLimits.stack prior _ _ _ _ S). }
  split.
  { apply (origin prior (answered i pi) _); [now rewrite symbol_answered|reflexivity]. }
  split.
  { apply (record prior (answered i pi) _); [now rewrite symbol_answered|reflexivity]. }
  split.
  { apply (session_trace prior (answered i pi) _); [now rewrite symbol_answered|reflexivity]. }
  split; [exact (ranges prior _ _ _ S)|].
  intros es u Path.
  split; [exact (Done _ _ _ _ _ _ S Path)|]. intros o Exit.
  destruct (continue_after prior _ _ (answered i pi) _ _ _ S eq_refl Path Exit)
    as (_ & t & w & At & Value & Made & _).
  exists t,w. split; [exact At|]. split; [exact Value|]. split; [exact Made|].
  destruct (P.caller_exit prior _ _ _ _ _ S Path Exit)
    as (k & Arg & Ok & last & result & Last & fs & F & tau & own & h & Events & Prefix & Names & Store & Low &
        Client & Inputs & _).
  change (Some (answered i pi) = Some k) in Arg. injection Arg as <-.
  assert (StoreEq : last = t) by (rewrite Last in At; destruct result; now injection At).
  rewrite StoreEq in Store, Low, Last, Client. subst o.
  destruct (P.retained_context _ _ _ _ _ Ok Names Low) as (ds & rev & Get & Ops).
  rewrite Get in Value. injection Value as <-.
  exists result,fs,F,tau,own,h. split; [reflexivity|]. split; [exact Events|].
  split; [exact Prefix|]. split; [exact Store|]. split; [exact Names|].
  split; [exact Client|]. split; [exact Inputs|].
  pose proof (P.transfer_exit prior _ _ (answered i pi) _ _ t result fs F tau own h
    S eq_refl Path Exit Events Prefix Names Store Low) as Transfer.
  split; [exact Transfer|].
  split; [exact (NativeUnrAcceptanceAssignment.assign_published prior _ _ _ _ _ Rep Ok Transfer)|].
  split.
  { eapply (exit_history prior (answered i pi));
      [rewrite symbol_answered; exact S|reflexivity|exact Path|exact Exit|destruct result; reflexivity]. }
  split.
  { intros x ArgExit Success.
    assert (Stored : stored_publications (NativeUnrImportedHistory.imported x prior) None t).
    { refine (after_definition prior x _ es u t _ _ Path _).
      - rewrite <- (symbol_answered i pi) in S. rewrite ArgExit in S. exact S.
      - change (Some (answered i pi) = Some (Define x)). now rewrite ArgExit.
      - now rewrite Success in Exit. }
    split; [exact Stored|]. refine (copies_ready _ _ _ _ Stored).
    intros name other token Read. rewrite ArgExit in Get.
    change (fetch (memory t) (context_place x) =
      Some (under F_definitions (enc_context ds rev))) in Get.
    change (fetch (memory t) (context_place x) = Some (under name (enc_context other token))) in Read.
    rewrite Read in Get. rewrite (same_context _ _ _ _ _ _ (some_same _ _ Get)). exact Made. }
  split.
  { intro Check. eapply resume_program; [exact Ok|destruct result; reflexivity|exact Check]. }
  split.
  - exists ds,rev. split; [reflexivity|]. split; [exact Ops|].
    destruct (P.receiver_value _ _ _ _ Ok) as (defs0 & rev0 & _ & Found).
    pose proof (proj1 (NativeUnrInputBoxes.live_location t _ _ Low Found)) as Fresh.
    split.
    + apply NativeUnrContextAssignment.assign_retained; [exact Names|exact Fresh|exact (proj1 Ops)].
    + apply NativeUnrContextLifetime.automatic_context; [exact Names|exact Fresh|exact (proj1 Ops)].
  - pose proof (proj1 (proj2 Ops)) as Here.
    destruct (NativeUnrReturnCopies.copy_context
      (NativeUnrTableLogic.with_client _ h) _ ds rev Names (proj1 Here)) as [Copy Local].
    exact (conj Copy (Local Here)).
Qed.

(* No image, logical context, gap classification or answer label is
   required from the caller, even after an exceptional exit. *)
Theorem every_object : forall prior, m7 (integrated prior) /\ all_locations prior /\
  (forall c, fit (open_machine c) -> live (open_before c) ->
    open_slots c (memory (open_before c)) = true ->
    native (open_machine c) (open_low_byte_first c) kernel_underlying
      (owners_of (memory (open_before c)) (open_arguments c)) ->
    real (enc_context (open_definitions c) (open_revision c)) ->
    covers prior entry_point (open_machine c) (open_before c) (open_context_argument c)
      [open_goal_argument c; open_evidence_argument c; open_limits_argument c]
      (enc_context (open_definitions c) (open_revision c))) /\
  (forall x owners, fit (open_host x) -> below (next (open_store x)) (memory (open_store x)) ->
    native (open_host x) (open_host_low_byte_first x) kernel_underlying owners ->
    exposes (memory (open_store x)) owners (RLoc (open_context_place x)) (open_context_before x) ->
    exposes (memory (open_store x)) owners (open_definition_argument x) (enc_any_definition (open_given x)) ->
    (forall p, open_definition_argument x = RMove p -> root p = open_context_cell x ->
      forall rest, NativeCxxValue.path p <> open_context_path x ++ rest) ->
    real (open_context_before x) ->
    covers prior define_point (open_host x) (open_store x) (RLoc (open_context_place x))
      [open_definition_argument x] (open_context_before x)).
Proof.
  intro prior. split; [exact (proj1 (execute prior))|]. split; [exact (locations prior)|]. split.
  - intros c Fit Live Slots Layout Past.
    destruct (proj2 (open_caller_complete c) (conj Live (conj Slots Layout))) as [im Image].
    pose proof (physical_history _ Past) as Made.
    pose proof (NativeUnrClosed.made_history _ Made _ _ eq_refl) as Chain.
    apply (from_ancestry source_host entered_from_callers simulated), built_admitted,
      admitted_context_exists in Chain as [C Of].
    destruct c as [E low dep s ds rev C0 P e lim a b d g].
    destruct (proj1 every_object_enters (OpenCall E low dep s ds rev C P e lim a b d g)
      im (fun _ => 0) Image Of Made) as (i & Start & Args & Store & Platform).
    refine (enter prior _ _ _ _ _ _ i Fit Past _ Start Args Store Platform).
    apply exact_argument. unfold open_slots in Slots. rewrite !andb_true_iff in Slots. tauto.
  - intros x owners Fit Low Layout Context Given Out Past.
    apply image_exact in Layout as [im Image].
    destruct (proj2 every_object_enters x owners im (fun _ => 0) Low Out
      (conj Image (conj Context Given)) (physical_history _ Past)) as (i & Start & Args & Store & Platform).
    refine (enter prior _ _ _ _ _ _ i Fit Past _ Start Args Store Platform).
    exact (borrow_fetch _ _ _ _ Context).
Qed.
