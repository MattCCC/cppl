(* Following operands in any order (NativeCxxOperands): the evaluation from left
   to right as before, and each operand that may be tried on its own, which must
   throw nothing but what the expression may and leave the store as it was. *)
From Stdlib Require Import ZArith List String Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxMachine NativeCxxOperands NativeCxxLogic.
Import ListNotations.
Local Open Scope exec_scope.

Lemma wp_store_now : forall (Q : state -> list (nat * cell) -> Prop) E s, Q s (memory s) -> wp store_now Q E s.
Proof. intros Q E s H. exists (Returned s (memory s)). split; [exists 0; intros d _; reflexivity | exact H]. Qed.
Lemma without_one : forall p ps M N R, assign false M p VMoved = Some N -> without ps N = R -> without (p :: ps) M = R.
Proof. intros p ps M N R A H. cbn [without]. rewrite A. exact H. Qed.
Lemma wp_steady : forall ps M N (Q : state -> unit -> Prop) E s,
  without ps M = Some N -> without ps (memory s) = Some N -> Q s tt -> wp (steady ps M) Q E s.
Proof.
  intros ps M N Q E s H H' K. exists (Returned s tt). split; [|exact K]. exists 0. intros d _. unfold steady. rewrite H, H'.
  rewrite (proj2 (heap_same_iff _ _) eq_refl). reflexivity.
Qed.
Lemma wp_steady_here : forall M (Q : state -> unit -> Prop) E s, memory s = M -> Q s tt -> wp (steady [] M) Q E s.
Proof. intros M Q E s H K. eapply wp_steady; [reflexivity | cbn [without]; rewrite H; reflexivity | exact K]. Qed.
Lemma wp_take_away : forall ps N (Q : state -> unit -> Prop) E s,
  without ps (memory s) = Some N -> Q (State N (next s)) tt -> wp (take_away ps) Q E s.
Proof.
  intros ps N Q E s H K. exists (Returned (State N (next s)) tt). split; [|exact K]. exists 0. intros d _. unfold take_away.
  rewrite H. reflexivity.
Qed.
Lemma wp_read_whole : forall r (Q : state -> unit -> Prop) E s, readable (memory s) r = true -> Q s tt -> wp (read_whole r) Q E s.
Proof. intros r Q E s H K. exists (Returned s tt). split; [|exact K]. exists 0. intros d _. unfold read_whole. rewrite H. reflexivity. Qed.

Fixpoint all_alone (X : state -> exception_kind -> Prop) (s : state) (us : list (list (exec rv) * operand)) : Prop :=
  match us with [] => True | (ms, m) :: us => wp (alone ms m) (fun _ _ => True) X s /\ all_alone X s us end.
Lemma all_alone_nth : forall X s us i ms m, all_alone X s us -> nth_error us i = Some (ms, m) ->
  wp (alone ms m) (fun _ _ => True) X s.
Proof.
  intros X s us. induction us as [|[ms0 m0] us IH]; intros [|i] ms m H E; try discriminate; destruct H as [H0 H].
  - injection E as <- <-. exact H0.
  - exact (IH i ms m H E).
Qed.
(* A successful store check is an observation. It changes neither
   the value of an operand nor the state delivered to the next one.
   The kernel proofs establish the checks even where execution itself
   allows effects. In particular a failed check proves nothing. *)
Lemma checked_sequence : forall A us (k : list rv -> exec A) d s o,
  all_spent us = [] ->
  in_turn true us k d s = Some o ->
  match o with
  | Returned _ _ | Raised _ _ => in_turn false us k d s = Some o
  | _ => True
  end.
Proof.
  intros A us. induction us as [|[role run names] us IH]; intros k d s o H R.
  - destruct o; exact R || exact I.
  - cbn [all_spent spent] in H. destruct names; [cbn [joined] in H|discriminate].
    cbn [in_turn act kind] in R |- *.
    destruct role; cbv beta iota zeta delta [watched store_now chain places_named ret steady without act spent] in R;
      unfold chain; destruct (run d s) as [[t r|t e| |]|] eqn:U;
      try (injection R as <-; exact I || reflexivity); try discriminate.
    all: try (destruct (heap_same _ _) eqn:B in R; [|injection R as <-; exact I]).
    all: eapply IH; [exact H|exact R].
Qed.

Lemma wp_sequence : forall A us (k : list rv -> exec A) Q E s,
  wp (in_turn true us k) Q E s ->
  wp (in_turn (match all_spent us with [] => false | _ => true end) us k) Q E s.
Proof.
  intros A us k Q E s H. destruct (all_spent us) eqn:S; [|exact H].
  destruct H as (o & [n R] & P). exists o. split; [|exact P].
  exists n. intros d L. pose proof (checked_sequence _ us k d s o S (R d L)) as K.
  destruct o; contradiction || exact K.
Qed.

Lemma wp_attempt : forall ms u E s, wp (alone ms u) (fun _ _ => True) E s ->
  wp (attempt ms u) (fun _ _ => True) E s.
Proof.
  intros ms [r m names] E s H. destruct ms; [destruct names|]; try exact H.
  destruct H as (o & [n R] & P). exists o. split; [|exact P].
  exists n. intros d L. specialize (R d L).
  cbv beta iota zeta delta [attempt alone watched store_now chain places_named ret steady without act spent] in R |- *.
  destruct (m d s) as [[t a|t e| |]|]; try exact R.
  destruct (heap_same _ _) in R; [exact R|injection R as <-; contradiction].
Qed.

Theorem wp_tried : forall E A us (k : exec A) (Q : state -> A -> Prop) (X : state -> exception_kind -> Prop) s,
  all_alone X s us -> wp k Q X s -> wp (tried E us k) Q X s.
Proof.
  intros E A us k Q X s H K. unfold wp, ends, tried. destruct (nth_error us (turn E (next s))) as [[ms m]|] eqn:N; [|exact K].
  destruct (wp_attempt _ _ _ _ (all_alone_nth X s us _ ms m H N)) as (o & [d R] & P).
  destruct o as [t []|t e| |]; try contradiction.
  - destruct K as (o & [d' R'] & K). exists o. split; [|exact K]. exists (Nat.max d d'). intros n L.
    rewrite (R n) by lia. apply R'. lia.
  - exists (Raised t e). split; [|exact P]. exists d. intros n L. rewrite (R n L). reflexivity.
Qed.
Theorem wp_among : forall E A fixed us (k : list rv -> exec A) (Q : state -> A -> Prop) (X : state -> exception_kind -> Prop) s,
  all_alone X s (trials fixed us) -> wp (in_turn true us k) Q X s -> wp (among E fixed us k) Q X s.
Proof. intros E A fixed us k Q X s H K. exact (wp_tried E A _ _ Q X _ H (wp_sequence _ _ _ _ _ _ K)). Qed.
