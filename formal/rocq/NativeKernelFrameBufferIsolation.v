(* The frame of a buffer update. Only the receiver and its own array
   can lose an existing cell. New storage is above the entry heap. *)
From Stdlib Require Import List ZArith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxLogic
  NativeCxxHeap NativeCxxHeapLogic NativeKernelFrameBuffer NativeKernelFrameBufferGrowth.
Import ListNotations.
Local Open Scope nat_scope.

Definition points M a data :=
  exists g size cap, lookup a M = Some (Cell g (frame data size cap)).

Lemma points_unique : forall M a d e, points M a d -> points M a e -> d = e.
Proof.
  intros M a [b|] [c|] [g [n [k L]]] [h [m [j R]]]; unfold frame in *;
    cbn [option_map] in *; unfold slot in *; congruence.
Qed.

Lemma owner : forall t w M a d xs cap, holds t w M a d xs cap -> points M a d.
Proof.
  intros t w M a d xs cap H. destruct (holds_object _ _ _ _ _ _ _ H) as [g L].
  exists g, (length xs), cap. exact L.
Qed.

Definition confined M n a N :=
  exists old current, points M a old /\ points N a current /\
    (current = old \/ exists b, current = Some b /\ n <= b) /\
    forall z v, lookup z M = Some v -> z <> a -> old <> Some z -> lookup z N = Some v.

Lemma same_cells : forall t w M n a d xs cap,
  holds t w M a d xs cap -> confined M n a M.
Proof.
  intros t w M n a d xs cap H. pose proof (owner _ _ _ _ _ _ _ H) as O.
  exists d, d. split; [exact O|]. split; [exact O|]. split; [now left|auto].
Qed.

Lemma store_cells : forall t w M n a d xs cap ys,
  holds t w M a d xs cap -> confined M n a (stored t M a d ys cap).
Proof.
  intros t w M n a d xs cap ys H. exists d, d. split; [eapply owner; exact H|].
  destruct (holds_object _ _ _ _ _ _ _ H) as [g L]. split.
  - exists g, (length ys), cap. unfold stored. destruct d as [b|].
    + destruct (holds_storage _ _ _ _ _ _ _ H) as [Ne _].
      rewrite lookup_put_other by lia. eapply lookup_put_same. exact L.
    + eapply lookup_put_same. exact L.
  - split; [now left|]. intros z v Z Ne D. unfold stored. destruct d as [b|].
    + rewrite !lookup_put_other by congruence. exact Z.
    + now rewrite lookup_put_other by exact Ne.
Qed.

Lemma replace_cells : forall t w M n a d xs cap fresh size space contents,
  holds t w M a d xs cap -> n <= fresh ->
  confined M n a
    (put a (frame (Some fresh) size space) (match d with Some b => drop b M | None => M end)
      ++ [(fresh, Cell 0 contents)]).
Proof.
  intros t w M n a d xs cap fresh size space contents H New.
  exists d, (Some fresh). split; [eapply owner; exact H|]. split.
  - destruct (holds_object _ _ _ _ _ _ _ H) as [g L]. exists g, size, space.
    apply lookup_app_old. eapply lookup_put_same. destruct d as [b|].
    + destruct (holds_storage _ _ _ _ _ _ _ H) as [Ne _].
      rewrite lookup_drop_other by lia. exact L.
    + exact L.
  - split; [right; now exists fresh|].
    intros z v Z Ne D. apply lookup_app_old. rewrite lookup_put_other by exact Ne.
    destruct d; [rewrite lookup_drop_other by congruence|]; exact Z.
Qed.

(* Distinct receiver cells alone would still allow shared storage.
   Record the separate condition on the data pointers explicitly. *)
Definition separate M a b := forall z, points M a (Some z) -> points M b (Some z) -> False.

Lemma separate_swap : forall M a b, separate M a b -> separate M b a.
Proof. unfold separate. eauto. Qed.

Lemma untouched : forall t w M n a N b data xs cap,
  forall u width d ys size, holds u width M a d ys size ->
  confined M n a N -> a <> b -> separate M a b ->
  holds t w M b data xs cap -> holds t w N b data xs cap.
Proof.
  intros t w M n a N b data xs cap u width d ys size A [old [current [O [_ [_ Rest]]]]] Ne Sep H.
  eapply holds_moved; [exact H| |].
  - destruct (holds_object _ _ _ _ _ _ _ H) as [g L]. rewrite L.
    eapply Rest; [exact L|lia|].
    intros Eq. subst old. pose proof (points_unique _ _ _ _ (owner _ _ _ _ _ _ _ A) O) as D.
    subst d. destruct (holds_storage _ _ _ _ _ _ _ A) as [_ [h P]].
    unfold frame in L. unfold slots in P. congruence.
  - intros z Eq. subst data. destruct (holds_storage _ _ _ _ _ _ _ H) as [_ [g L]].
    rewrite L. apply Rest; [exact L| |].
    + intros ->. destruct O as [i [j [k P]]]. unfold frame in P. unfold slots in L. congruence.
    + intros ->. exact (Sep z O (owner _ _ _ _ _ _ _ H)).
Qed.

Lemma separate_kept : forall M n a N b t w data xs cap,
  below n M -> confined M n a N -> separate M a b ->
  holds t w M b data xs cap -> holds t w N b data xs cap -> separate N a b.
Proof.
  intros M n a N b t w data xs cap B [old [current [O [Cur [Fresh _]]]]] Sep H K z P Q.
  pose proof (points_unique _ _ _ _ (owner _ _ _ _ _ _ _ K) Q) as D. subst data.
  pose proof (points_unique _ _ _ _ Cur P) as D. subst current.
  destruct Fresh as [<-|[f [Eq F]]].
  - exact (Sep z O (owner _ _ _ _ _ _ _ H)).
  - destruct (holds_storage _ _ _ _ _ _ _ H) as [_ [g L]].
    injection Eq as ->. specialize (B _ _ L). lia.
Qed.
