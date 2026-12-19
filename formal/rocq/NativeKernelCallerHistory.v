(* Derive the public entry counter from the caller's store history.
   The trace includes clock ticks on refused storage and the exit from
   a local scope on exceptions. It imposes no bounds on trace length. *)
From Stdlib Require Import List Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeCxxLogic NativeCxxFrames NativeKernelCallerLifetime.
Import ListNotations.
Local Open Scope nat_scope.

Definition progressed {A} s (o : outcome state A) :=
  match o with
  | Returned t _ | Raised t _ => advances_store s t
  | Undefined | Terminated => True
  end.
Definition tracks {A} (op : exec A) :=
  forall d s o, live s -> op d s = Some o -> progressed s o.

Lemma progress_after : forall A s t (o : outcome state A),
  advances_store s t -> progressed t o -> progressed s o.
Proof.
  intros A s t [u x|u e| |] P Q; [exact (store_trans _ _ _ P Q)|exact (store_trans _ _ _ P Q)|exact I|exact I].
Qed.

Lemma tracks_read : forall r, tracks (read r).
Proof.
  intros [v|p|p] d s o L R; cbn [read] in R.
  - injection R as <-. apply same_store; auto.
  - unfold load in R. destruct (fetch (memory s) p) as [[]|]; injection R as <-;
      first [exact I|apply same_store; auto].
  - unfold load in R. destruct (fetch (memory s) p) as [[]|]; injection R as <-;
      first [exact I|apply same_store; auto].
Qed.

Lemma tracks_write : forall b p w, tracks (store b p w).
Proof.
  intros b p w d s o L R. pose proof R as Done. unfold store in R.
  destruct (assign b (memory s) p w); injection R as <-;
    [exact (proj1 (write_progress _ _ _ _ _ _ L Done))|exact I].
Qed.

Lemma tracks_request : forall E ds, tracks (acquire E ds).
Proof.
  intros E ds d s o L R. unfold acquire in R.
  destruct (serve E (next s) 0 ds); injection R as <-; apply same_store; cbn; auto.
Qed.

Lemma tracks_chain : forall A B (op : exec A) (f : A -> exec B),
  tracks op -> (forall v, tracks (f v)) -> tracks (chain op f).
Proof.
  intros A B op f First Rest d s o L R. unfold chain in R.
  destruct (op d s) as [[t v|t e| |]|] eqn:Step; try discriminate.
  - pose proof (First _ _ _ L Step) as P.
    eapply progress_after; [exact P|exact (Rest v d t o (proj1 (proj2 P)) R)].
  - injection R as <-. exact (First _ _ _ L Step).
  - injection R as <-. exact I.
  - injection R as <-. exact I.
Qed.

Lemma tracks_handler : forall A (op : exec A) h, tracks op ->
  (forall e k, h e = Some k -> tracks k) -> tracks (catching op h).
Proof.
  intros A op h Run Handler d s o L R. unfold catching in R.
  destruct (op d s) as [[t v|t e| |]|] eqn:Step; try discriminate;
    try solve [injection R as <-; exact (Run _ _ _ L Step)].
  pose proof (Run _ _ _ L Step) as P. destruct (h e) as [k|] eqn:Match.
  - eapply progress_after; [exact P|exact (Handler _ _ Match d t o (proj1 (proj2 P)) R)].
  - injection R as <-. exact P.
Qed.

Lemma tracks_destructor : forall A (last : exec unit) (op : exec A),
  tracks last -> tracks op -> tracks (destroying last op).
Proof.
  intros A last op Cleanup Run d s o L R. unfold destroying in R.
  destruct (op d s) as [[t v|t e| |]|] eqn:Step; try discriminate;
    try solve [injection R as <-; exact I].
  all: pose proof (Run _ _ _ L Step) as P;
    destruct (last d t) as [[u x|u z| |]|] eqn:Exit; try discriminate; injection R as <-;
    first [exact I|exact (store_trans s t u P (Cleanup d t _ (proj1 (proj2 P)) Exit))].
Qed.

Lemma tracks_scope : forall A v (k : place -> exec A),
  (forall p, tracks (k p)) -> tracks (with_cell v k).
Proof.
  intros A v k Run d s o L R. unfold with_cell in R.
  pose proof (start_local s v L) as P.
  destruct (k (at_cell (next s)) d _) as [[t x|t e| |]|] eqn:Step; try discriminate;
    try solve [injection R as <-; exact I].
  all: pose proof (Run _ _ _ _ (proj1 (proj2 P)) Step) as Q;
    destruct (release (next s) t) as [u|] eqn:Exit; injection R as <-;
    first [exact I|exact (store_trans s t u (store_trans _ _ _ P Q)
      (proj1 (end_local _ _ _ (proj1 (proj2 Q)) Exit)))].
Qed.

Inductive edit : state -> state -> Prop :=
| BeginLocal s v : edit s (State ((next s,Cell 0 v) :: memory s) (S (next s)))
| EndLocal s a t : release a s = Some t -> edit s t
| WriteLocal s d b p w t : store b p w d s = Some (Returned t tt) -> edit s t
| Granted s d E ds t : acquire E ds d s = Some (Returned t tt) -> edit s t
| Refused s d E ds t e : acquire E ds d s = Some (Raised t e) -> edit s t.

Inductive history : state -> state -> Prop :=
| Idle s : history s s
| More s t u : history s t -> edit t u -> history s u.

Lemma edit_progress : forall s t, edit s t -> live s -> advances_store s t.
Proof.
  intros s t H. destruct H; intros L.
  - now apply start_local.
  - exact (proj1 (end_local _ _ _ L H)).
  - exact (proj1 (write_progress _ _ _ _ _ _ L H)).
  - exact (tracks_request E ds _ _ _ L H).
  - exact (tracks_request E ds _ _ _ L H).
Qed.

Theorem history_progress : forall s t, history s t -> live s -> advances_store s t.
Proof.
  intros s t H. induction H as [s|s t u H IH Change]; intros L.
  - apply same_store; auto.
  - specialize (IH L). exact (store_trans _ _ _ IH (edit_progress _ _ Change (proj1 (proj2 IH)))).
Qed.

Theorem caller_clock : forall n s, history (State [] n) s ->
  live s /\ below (next s) (memory s) /\ n <= next s.
Proof.
  intros n s H. destruct (history_progress _ _ H I) as [T [L _]].
  exact (conj L (conj (stacked_below _ _ L) T)).
Qed.

Theorem no_revived_borrow : forall s t p, live s -> history s t -> expired s p ->
  fetch (memory t) p = None /\ forall b v, assign b (memory t) p v = None.
Proof.
  intros s t p L H Old. apply expired_unreadable.
  exact (expired_later _ _ _ (history_progress _ _ H L) Old).
Qed.

Theorem no_reused_root : forall s t u a,
  live s -> release a s = Some t -> history t u -> lookup a (memory u) = None.
Proof.
  intros s t u a L End Tail. destruct (end_local _ _ _ L End) as (P & B & Gone).
  exact (retired_forever _ _ _ (history_progress _ _ Tail (proj1 (proj2 P))) B Gone).
Qed.
