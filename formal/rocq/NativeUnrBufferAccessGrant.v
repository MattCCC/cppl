(* The terminal world identifies whole marked cells throughout one
   actual prefix. A fresh cell counts only after its constructor call.
   Ordinary code never gets the receiver's special access rights. *)
From Stdlib Require Import List Bool Arith ZArith Relations.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeKernelProgram NativeKernelSourceDispatch NativeUnrTarget NativeUnrMachine NativeUnrHost
  NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrScope
  NativeUnrBufferJoin NativeUnrBufferStack NativeUnrBufferEndpoint
  NativeUnrBufferSteps NativeUnrBufferDefinitions NativeUnrBufferActive
  NativeUnrBufferGuarded NativeUnrBufferUnwind NativeUnrBufferVisible
  NativeUnrBufferOrigins NativeUnrBufferWorld NativeUnrBufferDirect
  NativeUnrBufferLinks NativeUnrBufferPermissions NativeUnrBufferAccessTransfer NativeUnrBufferDistance NativeUnrBufferAccessSteps NativeUnrBufferAccessControl
  NativeUnrBufferAccessPrograms NativeUnrMarks NativeUnrBufferInput NativeUnrBufferCalls
  NativeUnrBufferAgreement NativeUnrBufferClosures NativeUnrBufferStructural NativeUnrBufferWholeStore.
From CppL Require NativeUnrLibrary NativeUnrSource NativeUnrRun NativeCxxLogic.
Import ListNotations.
Local Open Scope nat_scope.
Local Abbreviation enter := (NativeUnrHost.entered captured).
Local Abbreviation open := (NativeUnrHost.opened captured).
Module L := NativeUnrLibrary.
Module Text := NativeUnrSource.
Local Abbreviation marks := NativeUnrRun.kernel_marks.

Definition handle i z p :=
  O.whole p /\ visible i p /\ In (root p) (O.held (world_at z)).

Section Grant.
Context {refs : reference_policy}.
Variable z : O.ghost * drawing.
Context {track : route}.
#[local] Instance selected : prefix_kind := FirstPrefix z.
Variable i : invocation.
Variable a n : nat.
Local Abbreviation safe := (protects i a n).
Local Abbreviation results := (permitted_value i a).
Local Abbreviation gives := (permitted_result i a).
Local Abbreviation reads := (NativeUnrBufferPermissions.read_place i a).

Lemma handle_birth : forall K j p k, mark_begins marks j = true ->
  O.whole p -> visible i p ->
  (handle i z p -> safe K (Invoke j [RLoc p] k)) ->
  safe K (Invoke j [RLoc p] k).
Proof.
  intros * Starts Whole Seen Body s G sigma Try.
  assert (Handle : handle i z p); [|exact (Body Handle s G sigma Try)].
  split; [exact Whole|]. split; [exact Seen|].
  apply (O.later_held _ _ _ (pending_later _ _ _ _ _ _ _ Try)).
  change (In (root p) (O.objects (ghosted G (Running (Invoke j [RLoc p] k) K s)))).
  unfold ghosted, O.after. rewrite Starts. now left.
Qed.

Lemma handle_fetch : forall p k K s G sigma v, handle i z p ->
  pending i a n G sigma (Running (Load p k) K s) ->
  ~ access_at i a (G,(sigma,Running (Load p k) K s)) ->
  fetch (memory s) p = Some v ->
  exists cl xs, v = VVec (RClass cl) xs.
Proof.
  intros * [Whole [_ Held]] Try Outside Get.
  pose proof (checked_before _ _ _ _ _ _ _ Try Outside) as [[[Tags _] _] _].
  pose proof Try as (_ & Ow & _ & _ & Run & _).
  destruct (frames_along _ _ _ Ow Run) as (H & [_ [_ [Bound _]]] & _).
  assert (Below : NativeCxxLogic.below (next s) (memory s)).
  { intros b cell Look. exact (Bound _ (in_map fst _ _ (NativeUnrBufferAgreement.lookup_in _ _ _ Look))). }
  pose proof (pending_later _ _ _ _ _ _ _ Try) as Later.
  pose proof (proj1 (O.later_old _ _ (root p) Later
    (NativeCxxLogic.fetch_root _ _ _ _ Get Below)) Held) as Before.
  destruct (whole_vector _ G _ _ _ Tags Whole (proj2 (listed_in _ _) Before) Get)
    as (cl & xs & Eq & _). now exists cl,xs.
Qed.

Definition under p K c := forall s G sigma, O.grant G = Some (root p) ->
  ~ pending i a n G sigma (Running c K s).
Lemma under_safe : forall p K c, safe K c -> under p K c.
Proof. intros * B s G sigma _. exact (B s G sigma). Qed.

(* On a granted step, the operation either addresses the receiver or
   has the ordinary right to access its operand. *)
Lemma under_step : forall p K c s,
  (forall q, reads_writes c q -> root q = root p /\ ready_command payload (memory s) c \/ root q <> a) ->
  provides (permitted_node i a) (Running c K s) ->
  (forall G sigma E pick ev y,
    pending i a n G sigma (Running c K s) ->
    ~ access_at i a (G,(sigma,Running c K s)) ->
    perform E enter open pick c K s = (ev,y) ->
    O.grant G = Some (root p) ->
    ~ pending i a n (ghosted G (Running c K s)) (rest_of (Running c K s) sigma) y) ->
  forall G sigma, O.grant G = Some (root p) -> ~ pending i a n G sigma (Running c K s).
Proof.
  intros * Right Add Body G sigma Grant Try.
  assert (Away : ~ access_at i a (G,(sigma,Running c K s))).
  { intro Hit. destruct (current_access _ _ _ _ _ _ _ Hit) as [No (q & Use & Eq)].
    destruct (Right _ Use) as [[Same Ready]|Other]; [apply (No Ready); now rewrite <- Eq,Same|exact (Other Eq)]. }
  destruct (continue_prefix _ _ _ _ _ _ Try Away Add) as (m & E & pick & ev & y & Le & Step & Next).
  apply (Body G sigma E pick ev y Try Away (ltac:(now injection Step)) Grant).
  exact (fewer _ _ _ _ _ _ _ (Nat.lt_le_incl _ _ Le) Next).
Qed.

(* Only the initial receiver read can reveal a pending append. The
   marked caller supplies the value property for this exact heap. *)
Lemma under_receiver : forall p K k s, handle i z p ->
  (forall cl xs, receiver_ready payload (memory s) (VVec (RClass cl) xs) k) ->
  (forall cl xs, results (VVec (RClass cl) xs) -> under p K (k (VVec (RClass cl) xs))) ->
  forall G sigma, O.grant G = Some (root p) -> ~ pending i a n G sigma (Running (Load p k) K s).
Proof.
  intros * Handle Ready Next. apply under_step; [|exact I|].
  { intros q [-> _]. left. split; [reflexivity|]. intros v _.
    destruct v; try exact I. destruct t; first [exact I|apply Ready]. }
  intros * Try Away Step Grant. cbn [perform] in Step.
  destruct (fetch (memory s) p) as [v|] eqn:Get; [|injection Step as _ <-; apply no_stop].
  destruct (handle_fetch _ _ _ _ _ _ _ Handle Try Away Get) as (cl & xs & ->).
  injection Step as _ <-. destruct Try as (_ & _ & _ & _ & _ & Heap & _).
  exact (Next cl xs (permitted_fetch i _ (permit_plain i a) _ _ _ _ _ Heap
    (proj1 (proj2 Handle)) Get) s G sigma Grant).
Qed.

Lemma under_load : forall p K q k, reads q ->
  (forall v, results v -> under p K (k v)) -> under p K (Load q k).
Proof.
  intros * [Seen Plain] Next s. apply under_step;
    [intros r [-> Whole]; right; exact (Plain Whole)|exact I|].
  intros * Try Away Step Grant. cbn [perform] in Step.
  destruct (fetch (memory s) q) as [v|] eqn:Get; [|injection Step as _ <-; apply no_stop].
  destruct Try as (_ & _ & _ & _ & _ & Heap & _).
  pose proof (permitted_fetch i _ (permit_plain i a) _ _ _ _ _ Heap Seen Get) as Good.
  destruct v; injection Step as _ <-; first [apply no_stop|exact (Next _ Good s G sigma Grant)].
Qed.

Lemma under_read : forall p K r k, gives r ->
  (forall v, results v -> under p K (k v)) -> under p K (L.read r k).
Proof.
  intros p K [v|q|q] k Good Next.
  - exact (Next _ Good).
  - exact (under_load p K q k Good Next).
  - exact (under_load p K q k (writable_read i a _ Good) Next).
Qed.

Lemma under_write : forall p K b v k, results v -> under p K k ->
  under p K (Write b p v k).
Proof.
  intros * Value Next s. apply under_step; [intros q ->; left; split; [reflexivity|exact I]|intros M Put; exact Value|].
  intros * Try Away Step Grant. cbn [perform] in Step.
  destruct (assign _ _ _ _); injection Step as _ <-; [apply Next; exact Grant|apply no_stop].
Qed.
Lemma under_acquire : forall p K ds k, catches i a n K -> under p K k ->
  under p K (Acquire ds k).
Proof.
  intros * Catch Next s. apply under_step; [intros q []|exact I|].
  intros * Try Away Step Grant. cbn [perform] in Step.
  destruct (serve _ _ _ _); injection Step as _ <-; [apply Catch|apply Next; exact Grant].
Qed.
End Grant.
