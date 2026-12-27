(* A mutable alias does not spring from a copied subtree. Trace a stored
   alias back to the first step presenting it to the store. *)
From Stdlib Require Import List Bool Arith ZArith Relations.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeCxxOperands NativeCxxLogic NativeCxxHeapLogic
  NativeKernelSelectorReplacement NativeKernelPathReplacement NativeKernelProjectionApart
  NativeKernelEncoding NativeKernelSourceDispatch NativeUnrTarget
  NativeUnrMachine NativeUnrMarks NativeUnrHost NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrScope
  NativeUnrBufferJoin NativeUnrBufferStack NativeUnrBufferEndpoint
  NativeUnrBufferDefinitions NativeUnrBufferActive NativeUnrBufferRoots
  NativeUnrBufferGuarded NativeUnrBufferUnwind NativeUnrBufferVisible
  NativeUnrBufferOrigins NativeUnrBufferWorld.
From CppL Require NativeUnrRun NativeUnrBufferTags NativeUnrContexts NativeKernelDefine.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.
Local Abbreviation enter := (NativeUnrHost.entered captured).
Local Abbreviation open := (NativeUnrHost.opened captured).

Definition is_link (link : value) :=
  match link with VPtr (Some _) | VSpan _ _ _ | VRef _ | VIter _ _ => True | _ => False end.

Section Link.
Variable link : value.
Hypothesis Alias : is_link link.
Local Abbreviation misses := (O.every (fun x => x <> link)).

Lemma absent_pair : forall a b, VPair a b <> link.
Proof. intros a b Eq. rewrite <- Eq in Alias. contradiction. Qed.

Lemma absent_set : forall st w v u, step_set st w v = Some u -> v <> link -> u <> link.
Proof.
  intros * Put _ Eq. rewrite <- Eq in Alias.
  pose proof (proj1 (O.step_set_nodes _ _ _ _ Put)) as Alike.
  destruct u; first [contradiction | exact (match Alike with end)].
Qed.

Lemma absent_get : forall route v w, path_get route v = Some w -> misses v -> misses w.
Proof. exact (O.every_path_get _ absent_pair). Qed.

Lemma absent_written : forall route w, misses w -> misses (path_written route w).
Proof.
  intros route w Good. destruct route as [|st tail] using rev_ind; [exact Good|].
  rewrite leaf_written. destruct st; try exact Good. destruct w; try exact Good.
  destruct fields as [|[f a] [|[g b] [|extra fs]]]; try exact Good.
  intros x [<-|Here]; [apply absent_pair|]. exact (Good x (or_intror Here)).
Qed.

Lemma absent_overlap : forall route w v u, path_set route w v = Some u ->
  misses w -> forall q y, path_get q u = Some y ->
    (forall x, path_get q v = Some x -> misses x) -> misses y.
Proof.
  intros * Put Good q y Get Old.
  destruct (divergent route q) eqn:D.
  { rewrite (path_write_frame _ _ _ _ Put _ D) in Get. exact (Old _ Get). }
  destruct (NativeUnrContexts.one_within _ _ D) as [[rest Sub]|[rest Sub]].
  - rewrite Sub, (descendant_observation _ _ _ _ rest Put) in Get.
    exact (absent_get _ _ _ Get (absent_written route w Good)).
  - rewrite Sub, NativeKernelDefine.path_set_app in Put.
    destruct (path_get q v) as [x|] eqn:Read; [|discriminate].
    destruct (path_set rest w x) as [z|] eqn:At; [|discriminate].
    rewrite (path_readback _ _ _ _ Put) in Get. injection Get as <-.
    exact (absent_written _ _ (O.every_path_set _ absent_pair absent_set _ _ _ _ At Good (Old _ eq_refl))).
Qed.

Definition absent i M :=
  NativeUnrBufferTags.tagged_with (fun _ c => misses (contents c)) (Nat.leb (next (store_at i))) M /\
  on_inputs i (fun _ => misses) M.

Lemma absent_fetch : forall i M, absent i M ->
  forall p v, visible i p -> fetch M p = Some v -> ~ In link (O.nodes v).
Proof.
  intros * [Fresh Args] p v [New|Under] Read Here.
  - unfold fetch in Read. destruct (lookup _ M) as [c|] eqn:Found; [|discriminate].
    destruct (current p c); [|discriminate].
    exact (absent_get _ _ _ Read (Fresh _ _ (O.lookup_in _ _ _ Found)
      (proj2 (Nat.leb_le _ _) New)) link Here eq_refl).
  - exact (Args _ _ Under Read link Here eq_refl).
Qed.

Lemma absent_entry : forall i, checking i -> owed i -> absent i (memory (store_at i)).
Proof.
  intros * Check Ow. split.
  - intros a c InM New. apply Nat.leb_le in New. exfalso.
    exact (proj1 (Nat.lt_nge _ _) (checking_below _ Check Ow a (in_map fst _ _ InM)) New).
  - intros p v Under Read x Here ->.
    pose proof (proj1 (below_argument _ _ _ _ Check Ow (extends_refl _) Under Read) link Here) as Tree.
    destruct link; try contradiction. match goal with t : option place |- _ => destruct t; contradiction end.
Qed.

Lemma absent_assignment : forall i M b p w N,
  absent i M -> assign b M p w = Some N -> misses w -> absent i N.
Proof.
  intros * [New Args] Put A. split.
  2: { refine (inputs_written _ _ _ _ _ _ _ Args Put _).
       intros * Write. exact (absent_overlap _ _ _ _ Write A). }
  unfold assign in Put.
  destruct (lookup _ M) as [cl|] eqn:Found; [|discriminate].
  destruct (current _ _); [|discriminate].
  destruct (path_set _ _ _) as [u|] eqn:Write; [|discriminate]. injection Put as <-.
  intros a c Here Fresh.
  destruct (update_member _ _ _ _ Here) as [Eq|Old]; [|exact (New _ _ Old Fresh)].
  injection Eq as <- <-.
  exact (O.every_path_set _ absent_pair absent_set _ _ _ _ Write A
    (New _ _ (O.lookup_in _ _ _ Found) Fresh)).
Qed.

Lemma absent_step : forall i G sigma x E pick ev y, checking i -> owed i ->
  led i G (sigma,x) -> holds_memory (absent i) x ->
  supplied_at (fun _ => misses) (fun _ _ => misses) x ->
  NativeUnrMachine.step E enter open pick x = Some (ev,y) -> holds_memory (absent i) y.
Proof.
  intros * Check Ow Run.
  refine (preserve_supplied _ _ _ _ _ _ _ _ _ _ _ _ _ _ Check Ow Run).
  - intros * H A Good. exact (absent_assignment _ _ _ _ _ _ H A Good).
  - intros * Bound [New Args] V. split.
    + intros a c [Eq|Old] Fresh; [injection Eq as <- <-; exact V|exact (New _ _ Old Fresh)].
    + exact (inputs_begin _ _ _ _ Check Ow Bound Args).
  - intros * Bound [New Args] Drop. split.
    + exact (NativeUnrBufferTags.preserve_release _ _ _ _ _ New Drop).
    + exact (inputs_release _ _ _ _ _ Check Ow Bound Args Drop).
Qed.

Definition carries c :=
  match c with
  | Begin v _ | Write _ _ v _ => In link (O.nodes v)
  | _ => False
  end.

Lemma chooses_link : forall v, In link (O.nodes v) \/ misses v.
Proof.
  intro v. destruct (existsb (value_same link) (O.nodes v)) eqn:SomeLink.
  - left. apply existsb_exists in SomeLink. destruct SomeLink as (x & Here & Eq).
    now apply value_same_iff in Eq as ->.
  - right. intros x Here ->.
    assert (Yes : existsb (value_same link) (O.nodes v) = true).
    { apply existsb_exists. exists link. split; [exact Here|now apply value_same_iff]. }
    congruence.
Qed.

Lemma presents_or_absent : forall x,
  (exists c K s, x = Running c K s /\ carries c) \/ supplied_at (fun _ => misses) (fun _ _ => misses) x.
Proof.
  intros [c K s| |]; try solve [right; exact I]. destruct c; try solve [right; exact I].
  - destruct (chooses_link v) as [Hit|Safe]; [left; eexists _,K,s; split; [reflexivity|exact Hit]|].
    right. intros N Put. exact Safe.
  - destruct (chooses_link v) as [Hit|Safe]; [left; eexists _,K,s; split; [reflexivity|exact Hit]|].
    right. exact Safe.
Qed.

(* A prior event on this execution. The test for absence is only over
   fresh cells and caller argument paths, not arbitrary caller siblings. *)

Definition published i G d :=
  exists H sigma c K s b e d',
    let x := Running c K s in
    led i H (sigma,x) /\ absent i (memory s) /\ carries c /\
    stepping i b (sigma,x) = Some (e,d') /\
    follows i (ghosted H x,d') (G,d) /\
    O.later (at_step H x) (at_step G (snd d)).

Lemma absent_or_published : forall i G d, checking i -> owed i -> led i G d ->
  holds_memory (absent i) (snd d) \/ published i G d.
Proof.
  intros * Check Ow Run. induction Run as [sigma|G [sigma x] a e d Run IH Step].
  - left. exact (absent_entry i Check Ow).
  - pose proof (LedNext i _ _ _ _ _ Run Step) as Next.
    pose proof Step as Tick. unfold stepping, pace in Tick. cbn [snd] in Tick.
    destruct (NativeUnrMachine.step _ _ _ _ _) as [[ev y]|] eqn:One; [|discriminate].
    injection Tick as <- <-.
    pose proof (later_step _ _ _ _ _ _ _ _ _ Check Ow Run Next One) as Later.
    destruct IH as [Empty|Prior].
    + destruct (presents_or_absent x) as [(c & K & s & -> & Has)|Safe].
      * right. eexists G,sigma,c,K,s,a,ev,_. split; [exact Run|]. split; [exact Empty|].
        split; [exact Has|]. split; [exact Step|]. split; [apply rt_refl|exact Later].
      * left. exact (absent_step _ _ _ _ _ _ _ _ Check Ow Run Empty Safe One).
    + right. destruct Prior as (H & tau & c & K & s & b & event & z &
        Lead & Empty & Has & Wrote & Tail & Old).
      exists H,tau,c,K,s,b,event,z. split; [exact Lead|]. split; [exact Empty|]. split; [exact Has|].
      split; [exact Wrote|]. split; [|exact (O.later_trans _ _ _ Old Later)].
      eapply rt_trans; [exact Tail|]. apply rt_step. split; [reflexivity|now exists a,ev].
Qed.

Theorem stored_origin : forall i G sigma c K s p v, checking i -> owed i ->
  led i G (sigma,Running c K s) -> visible i p -> fetch (memory s) p = Some v ->
  In link (O.nodes v) -> published i G (sigma,Running c K s).
Proof.
  intros * Check Ow Run Seen Read Here.
  destruct (absent_or_published _ _ _ Check Ow Run) as [Empty|Prior]; [|exact Prior].
  exact (False_rect _ (absent_fetch i (memory s) Empty p v Seen Read Here)).
Qed.

Definition installs s c :=
  match c with
  | Begin v _ => In link (O.nodes v)
  | Write b p v _ => In link (O.nodes v) /\ exists N, assign b (memory s) p v = Some N
  | _ => False
  end.

Theorem install_success : forall i H sigma c K s, checking i -> owed i ->
  led i H (sigma,Running c K s) -> carries c -> installs s c.
Proof.
  intros * Check Ow Run Has. destruct c; try contradiction; [|exact Has].
  split; [exact Has|]. exact (actual_access _ _ _ _ _ _ p Check Ow Run eq_refl).
Qed.
End Link.

(* Only the first presentation of a stored reference or iterator can
   separate the two policies. Its place must be a strict subobject of an
   already held cell. Neither pointers nor spans create such a difference. *)

Definition mutable_link link q := link = VRef q \/ exists j, link = VIter q j.

Definition isolated_publications :=
  forall i H sigma c K s q link,
    checking i -> owed i -> NativeUnrKernelMembers.fit (environment i) ->
    led i H (sigma,Running c K s) -> mutable_link link q -> ~ O.whole q ->
    absent link i (memory s) -> installs link s c -> ~ In (root q) (O.objects H).

Lemma introduced_at : forall policy i G sigma c K s, @value_sites policy ->
  checking i -> owed i -> NativeUnrKernelMembers.fit (environment i) ->
  led i G (sigma,Running c K s) -> @introduces policy i (now G s) (Running c K s).
Proof.
  intros * Sites Check Ow Fit Run.
  pose proof (Sites _ _ _ _ Check Ow Fit Run (@heap_prefix policy Sites _ _ _ Check Ow Fit Run)) as Add.
  destruct c; first [exact Add | exact I].
Qed.

Lemma stored_right : forall policy i G sigma c K s x, @value_sites policy ->
  checking i -> owed i -> NativeUnrKernelMembers.fit (environment i) ->
  led i G (sigma,Running c K s) -> installs x s c -> @link_right policy (now G s) x.
Proof.
  intros * Sites Check Ow Fit Run Store.
  pose proof (introduced_at _ _ _ _ _ _ _ Sites Check Ow Fit Run) as Add.
  destruct c; try contradiction.
  - destruct Store as [Here [N Put]]. exact (proj1 (proj1 (Add N Put) x Here)).
  - exact (proj1 (Add x Store)).
Qed.

Lemma earliest_right : @value_sites ReadLinks -> isolated_publications ->
  forall i G sigma c K s x, checking i -> owed i -> NativeUnrKernelMembers.fit (environment i) ->
  led i G (sigma,Running c K s) -> absent x i (memory s) -> carries x c ->
  @link_right WriteLinks (now G s) x.
Proof.
  intros Sites Apart * Check Ow Fit Run Empty Has.
  pose proof (install_success _ _ _ _ _ _ _ Check Ow Run Has) as Placed.
  pose proof (stored_right _ _ _ _ _ _ _ _ Sites Check Ow Fit Run Placed) as R.
  destruct x; try exact R.
  all: split; [exact (proj1 R)|intro Held].
  all: refine (Apart i G sigma c K s _ _ Check Ow Fit Run _ _ Empty Placed Held).
  all: first [left; reflexivity | right; eexists; reflexivity | intro W; exact (proj2 R W Held)].
Qed.

Lemma carried_right : @value_sites ReadLinks -> isolated_publications ->
  forall i G sigma c K s x, checking i -> owed i -> NativeUnrKernelMembers.fit (environment i) ->
  led i G (sigma,Running c K s) -> carries x c ->
  @link_right WriteLinks (now G s) x.
Proof.
  intros Sites Apart * Check Ow Fit Run Has.
  assert (Ali : is_link x \/ @link_right WriteLinks (now G s) x).
  { destruct x; try solve [left; exact I | right; exact I].
    all: match goal with t : option place |- _ => destruct t; first [left; exact I|right; exact I] end. }
  destruct Ali as [Link|Yes]; [|exact Yes].
  destruct (absent_or_published x Link _ _ _ Check Ow Run) as [Empty|Prior].
  { exact (earliest_right Sites Apart _ _ _ _ _ _ _ Check Ow Fit Run Empty Has). }
  destruct Prior as (H & tau & c' & K' & t & b & e & z & Lead & Empty & Seen & _ & _ & Later).
  pose proof (earliest_right Sites Apart _ _ _ _ _ _ _ Check Ow Fit Lead Empty Seen) as R.
  assert (Advance : O.later (now H t) (now G s)).
  { destruct c; try contradiction; destruct c'; try contradiction; exact Later. }
  exact (@link_later WriteLinks _ _ _ Advance R).
Qed.
(* A property of links can be changed without repeating the proof of
   field sizes or the proof of visibility of the stored targets. *)

Lemma transfer_sites : forall policy other,
  @value_sites policy ->
  (forall i G sigma c K s x, checking i -> owed i -> NativeUnrKernelMembers.fit (environment i) ->
   led i G (sigma,Running c K s) -> carries x c -> @link_right other (now G s) x) ->
  @value_sites other.
Proof.
  intros * Sites Transfer i G sigma [c K s| |] Check Ow Fit Run Heap; try exact I.
  pose proof (introduced_at _ _ _ _ _ _ _ Sites Check Ow Fit Run) as Add.
  pose proof (Transfer i G sigma c K s) as Keep.
  destruct c; try exact I.
  - intros N Put. destruct (Add N Put) as [V Leaf].
    split; [|exact Leaf]. intros x Here. split.
    + exact (Keep x Check Ow Fit Run Here).
    + exact (proj2 (V x Here)).
  - intros x Here. split.
    + exact (Keep x Check Ow Fit Run Here).
    + exact (proj2 (Add x Here)).
Qed.

Theorem write_links_exact : @value_sites WriteLinks <->
  @value_sites ReadLinks /\ isolated_publications.
Proof.
  split.
  - intro Sites. split.
    + refine (transfer_sites _ _ Sites _).
      intros * Check Ow Fit Run Has.
      pose proof (stored_right _ _ _ _ _ _ _ _ Sites Check Ow Fit Run
        (install_success _ _ _ _ _ _ _ Check Ow Run Has)) as R.
      destruct x; first [exact R | exact (O.free_ref _ _ R)].
    + unfold isolated_publications. intros * Check Ow Fit Run Mutable Part Empty Placed.
      pose proof (stored_right _ _ _ _ _ _ _ _ Sites Check Ow Fit Run Placed) as R.
      destruct Mutable as [->|[j ->]]; exact (proj2 R).
  - intros [Sites Apart].
    exact (transfer_sites _ _ Sites (carried_right Sites Apart)).
Qed.
