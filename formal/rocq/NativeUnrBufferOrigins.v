(* Trace an access back to the generation installed by an actual member
   on the same prefix. No condition on the links in unrelated values. *)
From Stdlib Require Import List Bool Arith ZArith Relations.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeKernelEncoding NativeKernelSourceDispatch NativeUnrTarget
  NativeUnrMachine NativeUnrMarks NativeUnrHost NativeUnrPlatforms NativeUnrEveryPlatform
  NativeUnrBufferJoin NativeUnrBufferCalls NativeUnrBufferHost NativeUnrBufferEndpoint
  NativeUnrBufferAgreement NativeUnrBufferTags NativeUnrBufferSteps
  NativeUnrBufferStack NativeUnrBufferProtection NativeUnrBufferGrants
  NativeUnrBufferDefinitions NativeUnrBufferActive NativeUnrBufferMemberAccess
  NativeUnrBufferGuarded NativeUnrBufferUnwind NativeUnrScope.
From CppL Require NativeUnrRun NativeUnrBufferVisible.
Import ListNotations.
Local Open Scope nat_scope.
Local Abbreviation marks := NativeUnrRun.kernel_marks.
Local Abbreviation enter := (NativeUnrHost.entered captured).
Local Abbreviation open := (NativeUnrHost.opened captured).
Local Abbreviation any_class := (fun (_ : nat) (_ : positive) => True).

Definition advances i (u v : O.ghost * drawing) :=
  fst v = ghosted (fst u) (snd (snd u)) /\
  exists a e, stepping i a (snd u) = Some (e,snd v).
Definition follows i := clos_refl_trans _ (advances i).

(* A successful write of this very cell by the holder of its grant.
   The edge itself and the remaining path are kept separately. *)
Definition posted i endpt a (cl : cell) :=
  exists H sigma p k ret K s old b e d,
    let x := Running (Write true p (contents cl) k) (Caller ret :: K) s in
    led i H (sigma,x) /\ O.grant H = Some a /\ root p = a /\ O.whole p /\
    lookup a (memory s) = Some old /\ generation cl = S (generation old) /\
    stepping i b (sigma,x) = Some (e,d) /\ follows i (ghosted H x,d) endpt.

Definition origin i endpt a (cl : cell) :=
  (exists t, contents cl = VVec (RClass t) []) \/ posted i endpt a cl.

Lemma advance_origin : forall i u v own x, advances i u v ->
  tags_with (origin i u) own x -> tags_with (origin i v) own x.
Proof.
  intros * One. destruct x as [c K s|ex K s|o]; [| |trivial].
  all: intros T a cl L H; destruct (T a cl L H) as [Empty|Write]; [now left|right].
  all: destruct Write as (G & sigma & p & k & ret & K' & t & old & b & e & d &
    Run & A & Root & W & Read & Gen & Step & Rest).
  all: exists G,sigma,p,k,ret,K',t,old,b,e,d; repeat split; try assumption.
  all: exact (rt_trans _ _ _ _ _ Rest (rt_step _ _ _ _ One)).
Qed.

Lemma called_origin : forall i u G sigma j args k K s,
  owed i -> led i G (sigma,Running (Invoke j args k) K s) ->
  tagged_with (origin i u) (listed G) (memory s) ->
  tagged_with (origin i u) (listed (ghosted G (Running (Invoke j args k) K s))) (memory s).
Proof.
  intros * Ow Run T a cl L H. apply listed_in in H.
  unfold ghosted, O.after in H. destruct (mark_begins marks j) eqn:B.
  - destruct (constructor_granted _ _ _ _ _ _ _ _ Ow Run B)
      as (p & -> & [(g & t & Read) [One _]] & _).
    destruct H as [<-|Old].
    + rewrite (in_lookup _ _ _ One L) in Read. injection Read as ->. left. now exists t.
    + exact (T a cl L (proj2 (listed_in _ _) Old)).
  - exact (T a cl L (proj2 (listed_in _ _) H)).
Qed.

Lemma posted_step : forall i G sigma x a b e d,
  led i G (sigma,x) -> O.grant G = Some a -> on_top any_class a x ->
  tags_with (origin i (ghosted G x,d)) (listed G) x ->
  stepping i b (sigma,x) = Some (e,d) ->
  tags_with (origin i (ghosted G x,d)) (listed (ghosted G x)) (snd d).
Proof.
  intros i G sigma [c K s|ex K s|o] a b e d Run Grant Top T Step; [| |discriminate].
  2: { destruct K as [|[] K]; try contradiction. injection Step as _ <-. exact T. }
  destruct K as [|[] K]; try contradiction.
  cbn [on_top] in Top.
  pose proof Step as One. unfold stepping, pace in One. cbn [snd NativeUnrMachine.step] in One.
  destruct c; try contradiction; cbn [perform] in One.
  - destruct (fetch _ _) as [[]|]; injection One as _ <-; first [exact T|exact I].
  - destruct structural; try contradiction. destruct v; try contradiction.
    match goal with t : rty |- _ => destruct t; try contradiction end.
    destruct Top as [Root [W _]]. unfold assign in One.
    destruct (lookup _ _) as [old|] eqn:Read; [|injection One as _ <-; exact I].
    destruct (current p old); [|injection One as _ <-; exact I].
    unfold O.whole in W. rewrite W in One. injection One as _ <-.
    intros addr cl InM H. apply NativeUnrBufferVisible.update_member in InM.
    destruct InM as [Eq|Old]; [|exact (T addr cl Old H)].
    injection Eq as <- <-. right. subst a.
    eexists G,sigma,p,_,_,_,s,old,b,_,_. cbn [contents generation].
    repeat split; first [exact Run |exact Grant |exact W |exact Read |exact Step |apply rt_refl].
  - destruct (lookup _ _) as [u|]; [destruct (current p u)|]; injection One as _ <-; first [exact T|exact I].
  - destruct (serve _ _ _ _); injection One as _ <-; exact T.
  - injection One as _ <-. exact T.
  - injection One as _ <-. exact T.
  - injection One as _ <-. exact I.
Qed.

Definition contact i :=
  exists G sigma c K s p,
    let d := (sigma,Running c K s) in
    led i G d /\ accounts (listed G) G /\ tagged (listed G) (memory s) /\
    tagged_with (origin i (G,d)) (listed G) (memory s) /\
    reads_writes c p /\ listed G (root p) = true.

Lemma at_contact : forall i G sigma x, led i G (sigma,x) ->
  accounts (listed G) G -> tags (listed G) x ->
  tags_with (origin i (G,(sigma,x))) (listed G) x ->
  (forall j args k K s, x <> Running (Invoke j args k) K s) ->
  strayb join (listed G) x = true -> contact i.
Proof.
  intros i G sigma [c K s| |] Run A T P Non Bad; try discriminate.
  assert (Hit : exists p, reads_writes c p /\ listed G (root p) = true).
  { destruct c; try discriminate.
    - destruct (object_held _ _ _ (fun a H => proj1 (A a H)) Bad) as [W I].
      exact (ex_intro _ p (conj (conj eq_refl W) (proj2 (listed_in _ _) I))).
    - destruct (object_held _ _ _ (fun a H => proj1 (A a H)) Bad) as [W I].
      exact (ex_intro _ p (conj (conj eq_refl W) (proj2 (listed_in _ _) I))).
    - exact (ex_intro _ p (conj eq_refl Bad)).
    - exact (False_rect _ (Non _ _ _ _ _ eq_refl)). }
  destruct Hit as [p RW]. exists G,sigma,c,K,s,p.
  exact (conj Run (conj A (conj T (conj P RW)))).
Qed.

(* Either a prefix already contains a client access, with all earlier
   installations accounted for, or both invariants still hold. *)
Theorem contact_or_origin : forall i G d, checking i -> owed i -> led i G d ->
  contact i \/ (guarded any_class G (snd d) /\ tags_with (origin i (G,d)) (listed G) (snd d)).
Proof.
  intros * Check Ow Run. induction Run as [sigma|G [sigma x] b e d Run IH Step].
  - right. split.
    + split; [intros addr cl Member Bad; discriminate|left; intros addr Bad; discriminate].
    + intros addr cl Member Bad. discriminate.
  - destruct IH as [Bad|[[T Mode] P]]; [now left|].
    assert (Edge : advances i (G,(sigma,x)) (ghosted G x,d)).
    { split; [reflexivity|now exists b,e]. }
    pose proof (advance_origin _ _ _ _ _ Edge P) as Future.
    pose proof Step as One. unfold stepping, pace in One. cbn [snd] in One.
    destruct (NativeUnrMachine.step _ _ _ _ _) as [[ev y]|] eqn:Tick; [|discriminate].
    injection One as <- <-.
    destruct Mode as [A|(a & H & Grant & Lower & Top)].
    + destruct (call_or_other x) as [(j & args & k & K & s & ->)|Non].
      * injection Tick as _ <-. right. split.
        -- refine (invoke_guarded any_class _ _ _ _ _ _ _ _ Ow Run T A _). intros. exact I.
        -- exact (called_origin _ _ _ _ _ _ _ _ _ Ow Run Future).
      * destruct (strayb join (listed G) x) eqn:B.
        { left. exact (at_contact _ _ _ _ Run A (forget_labels any_class (listed G) x T) P Non B). }
        destruct (outside_tags _ _ _ _ _ _ _ _ Check Ow Run A Non B Tick) as [Next Keep].
        right. split; [split; [exact (Keep _ T)|now left]|exact (Keep _ Future)].
    + right. split.
      * exact (granted_step any_class _ _ _ _ _ _ _ T H Grant Lower Top Tick).
      * exact (posted_step _ _ _ _ _ _ _ _ Run Grant Top Future Step).
Qed.

Lemma contact_access : client_access -> forall i, checking i -> owed i ->
  NativeUnrKernelMembers.fit (environment i) -> ~ contact i.
Proof.
  intros Access i Check Ow Fit (G & sigma & c & K & s & p & Run & A & T & _ & RW & H).
  exact (outside_access Access i G sigma c K s Check Ow Fit Run A T p RW H).
Qed.

(* This use of contact_or_origin does not assume the client property,
   even at an earlier time or on another choice of platform answers. *)
Theorem first_contact : forall i G sigma c K s p,
  checking i -> owed i -> led i G (sigma,Running c K s) ->
  accounts (listed G) G -> reads_writes c p -> listed G (root p) = true -> contact i.
Proof.
  intros * Check Ow Run A RW H.
  destruct (contact_or_origin _ _ _ Check Ow Run) as [Hit|[[T Mode] P]]; [exact Hit|].
  destruct Mode as [_|(a & L & Grant & _)].
  - exists G,sigma,c,K,s,p.
    exact (conj Run (conj A (conj (forget_labels any_class (listed G) (Running c K s) T)
      (conj P (conj RW H))))).
  - exact (False_rect _ (no_grant _ _ _ A L Grant)).
Qed.

(* A valid projection into a vector necessarily names a live element,
   with the generation of that vector if the address was versioned. *)
Lemma vector_projection : forall M p v g t xs,
  lookup (root p) M = Some (Cell g (VVec t xs)) -> fetch M p = Some v ->
  O.whole p \/ exists j tail w, NativeCxxValue.path p = PIdx j :: tail /\
    nth_error xs j = Some w /\ path_get tail w = Some v /\
    (version p = None \/ version p = Some g).
Proof.
  intros * Read Found. unfold fetch in Found. rewrite Read in Found.
  destruct (current p _) eqn:Cur; [|discriminate].
  unfold O.whole. destruct (NativeCxxValue.path p) as [|st tail]; [now left|right].
  destruct st; try discriminate. cbn [contents path_get step_get] in Found.
  match type of Found with context [nth_error xs ?j] =>
    destruct (nth_error xs j) as [w|] eqn:N; [exists j,tail,w|discriminate] end.
  split; [reflexivity|]. split; [exact N|]. split; [exact Found|].
  unfold current in Cur. destruct (version p) as [u|]; [|now left].
  apply Nat.eqb_eq in Cur. now right; subst u.
Qed.

Definition installed_element i point M p :=
  exists g t xs j tail w,
    lookup (root p) M = Some (Cell (S g) (VVec (RClass t) xs)) /\
    posted i point (root p) (Cell (S g) (VVec (RClass t) xs)) /\
    NativeCxxValue.path p = PIdx j :: tail /\ nth_error xs j = Some w /\
    (version p = None \/ version p = Some (S g)).

Lemma recorded_access : forall i point G M p v, tagged (listed G) M ->
  tagged_with (origin i point) (listed G) M ->
  listed G (root p) = true -> fetch M p = Some v ->
  O.whole p \/ installed_element i point M p.
Proof.
  intros * T P H R.
  destruct (lookup (root p) M) as [[g u]|] eqn:L;
    [|unfold fetch in R; rewrite L in R; discriminate].
  pose proof (NativeUnrBufferAgreement.lookup_in _ _ _ L) as Here.
  destruct (T _ _ Here H) as (t & xs & Eq). cbn [contents] in Eq. subst u.
  destruct (vector_projection _ _ _ _ _ _ L R) as [W|(j & tail & w & E & N & _ & Ver)]; [now left|].
  destruct (P _ _ Here H) as [(ty & Eq)|Posted].
  - injection Eq as _ ->. destruct j; discriminate.
  - right. destruct g as [|g].
    + destruct Posted as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? &
       _ & _ & _ & _ & _ & Gen & _). discriminate.
    + exists g,t,xs,j,tail,w. exact (conj L (conj Posted (conj E (conj N Ver)))).
Qed.

(* Only an actual, granted, generation-advancing write can give a client
   a writable path to a buffer element. *)

Definition client_target i G sigma c K s p :=
  let d := (sigma, Running c K s) in
  led i G d /\ accounts (listed G) G /\ tagged (listed G) (memory s) /\
  tagged_with (origin i (G,d)) (listed G) (memory s) /\
  active i G K s p /\ reads_writes c p /\ succeeds (memory s) c p /\
  (O.whole p \/ installed_element i (G,d) (memory s) p).

Theorem contact_target : forall i, checking i -> owed i ->
  contact i <-> exists G sigma c K s p, client_target i G sigma c K s p.
Proof.
  intros * Check Ow. split.
  - intros (G & sigma & c & K & s & p & Run & A & T & P & RW & H).
    pose proof (actual_access _ _ _ _ _ _ _ Check Ow Run RW) as Done.
    destruct (successful_fetch _ _ _ Done) as [v R].
    pose proof (proj1 (listed_in _ _) H) as Held.
    pose proof (held_automatic _ _ _ _ _ _ _ _ Check Ow Run Held R) as Auto.
    exists G,sigma,c,K,s,p.
    exact (conj Run (conj A (conj T (conj P (conj (conj Held Auto)
      (conj RW (conj Done (recorded_access _ _ _ _ _ _ T P H R)))))))).
  - intros (G & sigma & c & K & s & p & Run & A & T & P & [Held _] & RW & _).
    exists G,sigma,c,K,s,p.
    exact (conj Run (conj A (conj T (conj P (conj RW (proj2 (listed_in _ _) Held)))))).
Qed.

Theorem client_targets : client_access <-> forall i G sigma c K s p, checking i ->
  owed i -> NativeUnrKernelMembers.fit (environment i) -> ~ client_target i G sigma c K s p.
Proof.
  split.
  - intros Access i G sigma c K s p Check Ow Fit Hit.
    apply (contact_access Access _ Check Ow Fit). apply (contact_target _ Check Ow).
    now exists G,sigma,c,K,s,p.
  - intros Rest i G sigma c K s p Check Ow Fit Run A _ RW [Held _] _.
    destruct (proj1 (contact_target _ Check Ow)
      (first_contact _ _ _ _ _ _ _ Check Ow Run A RW (proj2 (listed_in _ _) Held)))
      as (H & tau & cmd & frames & t & q & Hit).
    exact (Rest _ _ _ _ _ _ _ Check Ow Fit Hit).
Qed.

Theorem zero_projection_excluded : forall i G sigma c K s p,
  client_target i G sigma c K s p -> version p = Some 0 -> O.whole p.
Proof.
  intros * (_ & _ & _ & _ & _ & _ & _ & [W|I]) Ver; [exact W|].
  destruct I as (g & t & xs & j & tail & w & _ & _ & _ & _ & [V|V]); congruence.
Qed.
