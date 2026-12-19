(* Fresh cell numbers and versioned references across arbitrary
   successful store operations, including exceptions during cleanup. *)
From Stdlib Require Import List Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeCxxLogic NativeCxxFrames.
Import ListNotations.
Local Open Scope nat_scope.

Fixpoint stacked (n : nat) (M : heap) : Prop :=
  match M with
  | [] => True
  | (a,_) :: rest => a < n /\ stacked a rest
  end.

Lemma stacked_below : forall M n, stacked n M -> below n M.
Proof.
  induction M as [|[a c] M IH]; intros n H; [apply below_nil|].
  destruct H as [L Tail]. apply below_cons; [|exact L].
  eapply below_later; [exact (IH _ Tail)|lia].
Qed.

Lemma stacked_later : forall M n m, stacked n M -> n <= m -> stacked m M.
Proof.
  intros [|[a c] M] n m H T; [exact I|].
  destruct H as [L Tail]. split; [lia|exact Tail].
Qed.

Lemma stacked_update : forall M n a c, stacked n M -> stacked n (update a c M).
Proof.
  induction M as [|[b d] M IH]; intros n a c H; [exact I|].
  destruct H as [L Tail]. cbn [update]. destruct (Nat.eqb a b).
  - exact (conj L Tail).
  - exact (conj L (IH _ _ _ Tail)).
Qed.

Definition live s := stacked (next s) (memory s).

(* A cell below the old clock cannot be recreated. The surviving cell
   has the same or a newer generation. Requiring no writes would lose
   structural mutations such as vector growth and map erasure. *)
Definition advances_store s t :=
  next s <= next t /\ live t /\
  forall a c, a < next s -> lookup a (memory t) = Some c ->
    exists b, lookup a (memory s) = Some b /\ generation b <= generation c.

Lemma same_store : forall s t, live s -> memory t = memory s -> next s <= next t ->
  advances_store s t.
Proof.
  intros s t L Eq Time. split; [exact Time|]. split.
  - unfold live. rewrite Eq. exact (stacked_later _ _ _ L Time).
  - intros a c _ Read. rewrite Eq in Read. exists c. auto.
Qed.

Lemma store_trans : forall s t u,
  advances_store s t -> advances_store t u -> advances_store s u.
Proof.
  intros s t u [A [_ First]] [B [L Last]]. split; [lia|]. split; [exact L|].
  intros a c Bound Read. destruct (Last a c ltac:(lia) Read) as (b & R & G).
  destruct (First a b Bound R) as (d & S & H). exists d. split; [exact S|lia].
Qed.

Lemma start_local : forall s v, live s ->
  advances_store s (State ((next s,Cell 0 v) :: memory s) (S (next s))).
Proof.
  intros s v L. split; [cbn; lia|]. split; [split; [cbn; lia|exact L]|].
  intros a c B Read. cbn [memory lookup] in Read.
  rewrite (proj2 (Nat.eqb_neq a (next s)) (Nat.lt_neq _ _ B)) in Read. exists c. auto.
Qed.

Lemma end_local : forall s t a, live s -> release a s = Some t ->
  advances_store s t /\ a < next t /\ lookup a (memory t) = None.
Proof.
  intros [M n] t a L Done. unfold release in Done. cbn [memory next] in Done.
  destruct M as [|[b c] M]; [discriminate|].
  destruct (Nat.eqb_spec a b) as [->|]; [|discriminate].
  injection Done as <-. destruct L as [B Tail].
  pose proof (stacked_below _ _ Tail) as Old.
  cbn [next memory]. split.
  - split; [cbn; lia|]. split; [exact (stacked_later _ _ _ Tail (Nat.lt_le_incl _ _ B))|].
    intros i d _ Read. cbn [memory] in Read. exists d. split; [|lia].
    apply lookup_there; [exact Read|]. specialize (Old _ _ Read). lia.
  - split; [exact B|]. destruct (lookup b M) as [d|] eqn:R; [|reflexivity].
    specialize (Old _ _ R). lia.
Qed.

Theorem write_progress : forall s t structural p w d,
  live s -> store structural p w d s = Some (Returned t tt) ->
  advances_store s t /\
  exists old new, lookup (root p) (memory s) = Some old /\
    lookup (root p) (memory t) = Some new /\
    generation new = if structural then S (generation old) else generation old.
Proof.
  intros [M n] t structural p w d L Done.
  unfold store, assign in Done. cbn [memory next] in Done.
  destruct (lookup (root p) M) as [old|] eqn:R; [|discriminate].
  destruct (current p old); [|discriminate].
  destruct (path_set (path p) w (contents old)) as [v|]; [|discriminate].
  injection Done as <-. cbn [memory next]. split.
  - split; [cbn; lia|]. split; [now apply stacked_update|].
    intros a c _ Read. cbn [memory] in Read |- *.
    rewrite (lookup_update _ _ _ _ _ R) in Read.
    destruct (Nat.eqb_spec a (root p)) as [->|].
    + injection Read as <-. exists old. split; [exact R|]. cbn. destruct structural; lia.
    + exists c. auto.
  - eexists old,_. split; [exact R|]. split; [apply update_same with (d:=old); exact R|reflexivity].
Qed.

Theorem retired_forever : forall s t a,
  advances_store s t -> a < next s -> lookup a (memory s) = None ->
  lookup a (memory t) = None.
Proof.
  intros s t a [_ [_ History]] B Gone. destruct (lookup a (memory t)) as [c|] eqn:R; [|reflexivity].
  destruct (History _ _ B R) as (b & Old & _). congruence.
Qed.

Definition expired (s : state) (p : place) :=
  root p < next s /\
  match lookup (root p) (memory s) with
  | None => True
  | Some c => exists g, version p = Some g /\ g < generation c
  end.

Theorem expired_later : forall s t p, advances_store s t ->
  expired s p -> expired t p.
Proof.
  intros s t p [Time [_ History]] [B Old]. split; [lia|].
  destruct (lookup (root p) (memory t)) as [c|] eqn:R; [|exact I].
  destruct (History _ _ B R) as (b & First & G). rewrite First in Old.
  destruct Old as (g & V & Less). exists g. split; [exact V|lia].
Qed.

Theorem expired_unreadable : forall s p, expired s p ->
  fetch (memory s) p = None /\ forall structural w,
    assign structural (memory s) p w = None.
Proof.
  intros s p [_ Old]. unfold fetch, assign.
  destruct (lookup (root p) (memory s)) as [c|]; [|auto].
  destruct Old as (g & V & G). unfold current. rewrite V.
  rewrite (proj2 (Nat.eqb_neq g (generation c)) (Nat.lt_neq _ _ G)). auto.
Qed.

Theorem structural_expiry : forall s t p w d q c,
  live s -> store true p w d s = Some (Returned t tt) ->
  root q = root p -> lookup (root q) (memory s) = Some c ->
  version q = Some (generation c) -> expired t q.
Proof.
  intros s t p w d q c L Done Same Old Version.
  destruct (write_progress _ _ _ _ _ _ L Done)
    as ([Time _] & x & y & A & B & G).
  rewrite <- Same in A,B. rewrite Old in A. injection A as <-.
  split.
  - pose proof (stacked_below _ _ L _ _ Old). lia.
  - rewrite B. exists (generation c). split; [exact Version|cbn in G; lia].
Qed.
