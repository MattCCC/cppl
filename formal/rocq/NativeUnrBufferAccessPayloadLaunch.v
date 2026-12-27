(* Public reference binding retains the source of the proposition whether
   it was borrowed from the caller or materialized by this invocation. *)
From Stdlib Require Import List Bool Arith ZArith Relations String Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeKernelProgram NativeKernelSourceDispatch NativeUnrTarget NativeUnrMachine NativeUnrHost
  NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrScope
  NativeUnrBufferJoin NativeUnrBufferStack NativeUnrBufferEndpoint
  NativeUnrBufferSteps NativeUnrBufferDefinitions NativeUnrBufferActive
  NativeUnrBufferGuarded NativeUnrBufferUnwind NativeUnrBufferVisible
  NativeUnrBufferOrigins NativeUnrBufferWorld NativeUnrBufferDirect
  NativeUnrBufferLinks NativeUnrBufferPermissions NativeUnrBufferDistance NativeUnrBufferAccessSteps NativeUnrBufferAccessControl
  NativeUnrBufferAccessPrograms NativeUnrBufferAccessGrant
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxTyping NativeKernelEncoding NativeUnrBufferReview NativeUnrBufferProtection NativeUnrMarks NativeUnrBufferInput NativeUnrBufferCalls
  NativeUnrBufferAgreement NativeUnrBufferClosures NativeUnrBufferStructural NativeUnrBufferWholeStore
  NativeUnrBufferDecl NativeUnrBufferAccessMembers NativeUnrBufferAccessHandles
  NativeUnrBufferPrograms NativeUnrBufferBindings NativeUnrBufferStatements NativeUnrBufferAccessBinding
  NativeUnrBufferAccessPlans NativeUnrBufferRoots NativeUnrBufferCountOrigin NativeUnrBufferCounts
  NativeUnrBufferAccessLaunch NativeUnrBufferAccessPayloadParent NativeUnrEntry.
From CppL Require NativeUnrLibrary NativeUnrSource NativeUnrRun NativeCxxLogic NativeUnrBufferWholeUses NativeUnrMarksSurvey NativeUnrBufferAccessArithmetic
  NativeUnrCalls NativeUnrArgumentPositions KernelEntry NativeKernelGuardWalks NativeKernelGuardEntry.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module L := NativeUnrLibrary.
Module A := NativeUnrBufferAccessArithmetic.

Definition place_of b r :=
  match r with RVal _ => at_cell b | RLoc p | RMove p => p end.
Definition next_after b r :=
  match r with RVal _ => S b | _ => b end.

Lemma placed_goal : forall i c p e l,
  arguments i = [c;p;e;l] ->
  argument_slot i (place_of (next_after (next (store_at i)) c) p).
Proof.
  intros * Args. destruct p as [v|q|q].
  - right. unfold materialized,placed. rewrite Args. destruct c,e,l;
      cbn [installation fold_left fst snd install root at_cell next next_after place_of]; lia.
  - left. exists q,[]. rewrite Args. split; [left; now right; left|].
    split; [reflexivity|now rewrite app_nil_r].
  - left. exists q,[]. rewrite Args. split; [right; now right; left|].
    split; [reflexivity|now rewrite app_nil_r].
Qed.

Section Handles.
Context {refs : reference_policy}.
Variable z : O.ghost * drawing.
Context {track : route}.
#[local] Instance this_prefix : prefix_kind := FirstPrefix z.
Variable i : invocation.
Variable a n : nat.
Local Abbreviation safe := (protects i a n).
Local Abbreviation gives := (permitted_result i a).
Local Abbreviation writes := (write_place i a).
Local Abbreviation caught := (NativeUnrBufferDistance.catches i a n).
Local Abbreviation mutable := (A.write_target i a).
Local Abbreviation checked := (bound_result i a n).
Local Abbreviation regular := (@respects stack_only unobserved _).
Local Abbreviation public := (parameters z i a NativeKernelGuardWalks.check_scope).

Definition at_clock b (p : L.prog rv) :=
  forall K k, caught K -> (forall v, safe K (k v)) ->
    (forall v, @scoped stack_only unobserved K closed (k v)) ->
    forall s, next s = b -> excludes i a n (Running (p k) K s).

Lemma peek_clock : forall b p k K, writes p ->
  (forall v s, next s = b -> excludes i a n (Running (k v) K s)) ->
  forall s, next s = b -> excludes i a n (Running (Peek p k) K s).
Proof.
  intros * [_ Other] Next s Eq G sigma Try.
  assert (Away : forall q, reads_writes (Peek p k) q -> root q <> a).
  { intros q [-> _]. exact Other. }
  destruct (continue_command _ _ _ _ _ _ _ _ Try Away I)
    as (m & E & pick & ev & y & Le & Step & Pending).
  cbn [perform] in Step. destruct (fetch _ _) as [v|]; injection Step as _ <-.
  - exact (Next v s Eq _ _ (fewer _ _ _ _ _ _ _ (Nat.lt_le_incl _ _ Le) Pending)).
  - exact (no_stop _ _ _ _ _ _ Pending).
Qed.

Lemma bind_public : forall b cl r (body : place -> L.prog rv),
  gives r -> mutable r -> (forall p, regular (body p)) ->
  (writes (place_of b r) -> at_clock (next_after b r) (body (place_of b r))) ->
  at_clock b (L.bind_reference kernel_layout (RClass cl) r body).
Proof.
  intros b cl [v|p|p] body Good Writable Scoped Body K k Catch Return Tail.
  - intros s <-. cbn [L.bind_reference L.initialize]. unfold L.sequel.
    destruct (coerce _ _ _ _) as [w|] eqn:Convert; [|apply protect_fault].
    intros G sigma Try.
    change (NativeUnrBufferDistance.pending i a n G sigma (Running
      (Begin w (fun p => body p (fun u => Leave (k u)))) K s)) in Try.
    pose proof Try as (_ & _ & _ & _ & Run & _).
    pose proof (permitted_conversion _ _ _ _ _ _ Convert Good) as Value.
    destruct (continue_command _ _ _ _ _ _ _ _ Try (fun p H => match H with end) Value)
      as (m & E & pick & ev & y & Le & Step & Pending).
    injection Step as _ <-.
    assert (Right : writes (at_cell (next s))).
    { refine (ordinary_begin _ _ _ _ _ _ _ _ _ Pending G eq_refl Run _).
      refine (no_open (Automatic (next s)::K) _ _ _ _). apply Scoped. intro u. exact (Tail u). }
    refine (Body Right (Automatic (next s)::K) (fun u => Leave (k u))
      (catch_automatic _ _ _ _ _ Catch) _ _ (born w s) eq_refl _ _
      (fewer _ _ _ _ _ _ _ (Nat.lt_le_incl _ _ Le) Pending)).
    + intros u. apply protect_leave. exact (Return u).
    + intros u. exact (Tail u).
  - pose proof (Writable p eq_refl) as Right. apply (peek_clock b p _ K Right).
    intros v s Eq. destruct (_ || _); [exact (Body Right K k Catch Return Tail s Eq)|apply protect_fault].
  - apply (peek_clock b p _ K Good).
    intros v s Eq. destruct (_ || _); [exact (Body Good K k Catch Return Tail s Eq)|apply protect_fault].
Qed.

Definition public_input := forall c p e l,
  public (public_names c p e l) -> writes c -> writes p -> writes e -> writes l ->
  input_reference i (public_names c p e l) "proposition" ->
  checked (bound_body c p e l) (fun _ => True).

Lemma public_placement : forall c p e l,
  arguments i = [c;p;e;l] -> Forall (fun r => gives r /\ mutable r) [c;p;e;l] ->
  public_input -> at_clock (next (store_at i)) (top_call [c;p;e;l]).
Proof.
  intros * Args Values Body. rewrite top_arguments.
  destruct (Forall_inv Values) as [C MC]. apply Forall_inv_tail in Values.
  destruct (Forall_inv Values) as [P MP]. apply Forall_inv_tail in Values.
  destruct (Forall_inv Values) as [E ME]. apply Forall_inv_tail in Values.
  destruct (Forall_inv Values) as [L ML].
  apply bind_public; [exact C|exact MC| |].
  - intro. repeat (apply reference_scope; intro). apply public_scope.
  - intros RC. apply bind_public; [exact P|exact MP| |].
    + intro. repeat (apply reference_scope; intro). apply public_scope.
    + intros RP. apply bind_public; [exact E|exact ME| |].
      * intro. apply reference_scope. apply public_scope.
      * intros RE. apply bind_public; [exact L|exact ML|apply public_scope|].
        intros RL K k Catch Next Tail s _.
        refine (Body _ _ _ _ (public_bindings z i a _ _ _ _ RC RP RE RL) RC RP RE RL _
          K k Catch (fun v _ => Next v) Tail s).
        exists (place_of (next_after (next (store_at i)) c) p), (RClass C_Proposition).
        exact (conj (placed_goal _ _ _ _ _ Args) eq_refl).
Qed.
End Handles.

Lemma input_start {refs : reference_policy} {track : route} : forall z i a,
  (forall n, checking i -> owed i -> NativeUnrKernelMembers.fit (NativeUnrTarget.environment i) ->
    next (store_at i) <= a -> public_input z i a n) ->
  forall n, @excludes refs (FirstPrefix z) i a n (launched i (symbol i)).
Proof.
  intros z i a Body n G sigma Try.
  pose proof Try as (Check & Ow & Fit & Fresh & _).
  destruct (public_arguments i Check) as [Symbol (c & p & e & l & Args)].
  pose proof (public_values i a Check Ow Fresh) as Values. rewrite Args in Values.
  unfold launched in Try. rewrite Symbol,Args in Try.
  destruct (continue_command _ _ _ _ _ _ _ _ Try (fun q H => match H with end) I)
    as (m & E & pick & ev & y & Le & Step & Pending).
  injection Step as _ <-. rewrite top_enter in Pending.
  refine (public_placement z i a m c p e l Args Values (Body m Check Ow Fit Fresh)
    [Caller Return] Return _ _ _ (store_at i) eq_refl _ _ Pending).
  + apply catch_caller, catch_nil.
  + intros r. apply protect_return, return_out.
  + intros. exact I.
Qed.
