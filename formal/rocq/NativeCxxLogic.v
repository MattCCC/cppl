(* Reasoning about computations of NativeCxxMachine.

   wp m Q E s: started in s, m ends; it does nothing undefined and never
   terminates the program; if it returns, Q holds of the state and the value,
   and if it throws, E holds of the state and the exception. To end is to have
   one outcome at every depth from some depth on, so a wp speaks about every
   run: one at a smaller depth has the same outcome or none (NativeCxxDepth).

   The store is a list of cells, the newest first. Objects the code under
   proof creates are explicit cells; objects of its callers are known only by
   what a place reads there, as facts `fetch M p = Some v` about the store M
   the code started in, which hold in every store that extends M. *)
From Stdlib Require Import ZArith List String Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxMachine.
Import ListNotations.
Local Open Scope exec_scope.

Definition heap := list (nat * cell).

(* m ends in the outcome o. *)
Definition ends {A} (m : exec A) (s : state) (o : outcome state A) : Prop := exists n, forall d, n <= d -> m d s = Some o.
Definition wp {A} (m : exec A) (Q : state -> A -> Prop) (E : state -> exception_kind -> Prop) (s : state) : Prop :=
  exists o, ends m s o /\ match o with Returned t a => Q t a | Raised t e => E t e | Undefined | Terminated => False end.

(* A computation that ends at any depth. *)
Lemma wp_now : forall A (m : exec A) t a (Q : state -> A -> Prop) E s, (forall d, m d s = Some (Returned t a)) -> Q t a -> wp m Q E s.
Proof. intros A m t a Q E s H HQ. exists (Returned t a). split; [exists 0; intros d _; apply H | exact HQ]. Qed.
Lemma wp_now_raises : forall A (m : exec A) t e (Q : state -> A -> Prop) (E : state -> exception_kind -> Prop) s,
  (forall d, m d s = Some (Raised t e)) -> E t e -> wp m Q E s.
Proof. intros A m t e Q E s H HE. exists (Raised t e). split; [exists 0; intros d _; apply H | exact HE]. Qed.

(* H is the claim about what the computation returns, which needs no depth. *)
Ltac returns_by H := cbv beta; first [exact H | refine (wp_now _ _ _ _ _ _ _ (fun _ => eq_refl) _); returns_by H].

Lemma wp_mono : forall A (m : exec A) (Q Q' : state -> A -> Prop) (E E' : state -> exception_kind -> Prop) s,
  wp m Q E s -> (forall t a, Q t a -> Q' t a) -> (forall t e, E t e -> E' t e) -> wp m Q' E' s.
Proof. intros A m Q Q' E E' s [o [R H]] HQ HE. exists o. split; [exact R|]. destruct o; auto. Qed.

(* Control. *)
Lemma wp_ret : forall A (a : A) (Q : state -> A -> Prop) E s, Q s a -> wp (ret a) Q E s.
Proof. intros A a Q E s H. exact (wp_now A (ret a) s a Q E s (fun _ => eq_refl) H). Qed.
Lemma wp_chain : forall A B (m : exec A) (f : A -> exec B) Q E s,
  wp m (fun t a => wp (f a) Q E t) E s -> wp (chain m f) Q E s.
Proof.
  intros A B m f Q E s [o [[n R] H]]. destruct o as [t a|t e| |]; try contradiction.
  - destruct H as [o [[n' R'] H]]. exists o. split; [|exact H]. exists (Nat.max n n'). intros d L. unfold chain.
    rewrite R by lia. apply R'. lia.
  - exists (Raised t e). split; [|exact H]. exists n. intros d L. unfold chain. rewrite R by exact L. reflexivity.
Qed.
(* Swapping two objects in one vector must not invalidate the second operand
   before its write. A saved place into the old storage is stale afterwards. *)
Lemma swap_vector_objects : forall c x y d,
  let p := Place 0 (Some 0) [PIdx 0] in
  let q := Place 0 (Some 0) [PIdx 1] in
  let pair a b := VVec (RClass c) [VObj c a; VObj c b] in
  let before := State [(0, Cell 0 (pair x y))] 1 in
  let after := State [(0, Cell 1 (pair y x))] 1 in
  swap (RLoc p) (RLoc q) d before = Some (Returned after (RVal VUnit)) /\
  load p d after = Some Undefined /\ load q d after = Some Undefined.
Proof. intros. repeat split. Qed.

Lemma swap_distinct_objects : forall c x y d,
  let before := State [(0, Cell 0 (VObj c x)); (1, Cell 0 (VObj c y))] 2 in
  let after := State [(0, Cell 1 (VObj c y)); (1, Cell 1 (VObj c x))] 2 in
  swap (RLoc (at_cell 0)) (RLoc (at_cell 1)) d before = Some (Returned after (RVal VUnit)).
Proof. reflexivity. Qed.

Lemma swap_vector_scalars : forall k x y d,
  let p := Place 0 (Some 0) [PIdx 0] in
  let q := Place 0 (Some 0) [PIdx 1] in
  let pair a b := VVec (RInt k) [VInt k a; VInt k b] in
  let before := State [(0, Cell 0 (pair x y))] 1 in
  let after := State [(0, Cell 0 (pair y x))] 1 in
  swap (RLoc p) (RLoc q) d before = Some (Returned after (RVal VUnit)) /\
  fetch (memory after) p = Some (VInt k y) /\ fetch (memory after) q = Some (VInt k x).
Proof. intros. repeat split. Qed.
Lemma wp_chain_ret : forall A B (a : A) (f : A -> exec B) Q E s, wp (f a) Q E s -> wp (chain (ret a) f) Q E s.
Proof. intros. apply wp_chain, wp_ret. assumption. Qed.
Lemma wp_raise : forall A e (Q : state -> A -> Prop) (E : state -> exception_kind -> Prop) s, E s e -> wp (raise e) Q E s.
Proof. intros A e Q E s H. exact (wp_now_raises A (raise e) s e Q E s (fun _ => eq_refl) H). Qed.
Lemma wp_of_option : forall A (o : option A) a (Q : state -> A -> Prop) E s, o = Some a -> Q s a -> wp (of_option o) Q E s.
Proof. intros. subst. apply wp_ret. assumption. Qed.
Lemma wp_catching : forall A (m : exec A) h Q E s,
  wp m Q (fun t e => match h e with Some k => wp k Q E t | None => E t e end) s -> wp (catching m h) Q E s.
Proof.
  intros A m h Q E s [o [[n R] H]]. destruct o as [t a|t e| |]; try contradiction.
  - exists (Returned t a). split; [|exact H]. exists n. intros d L. unfold catching. rewrite R by exact L. reflexivity.
  - destruct (h e) as [k|] eqn:K.
    + destruct H as [o [[n' R'] H]]. exists o. split; [|exact H]. exists (Nat.max n n'). intros d L. unfold catching.
      rewrite R, K by lia. apply R'. lia.
    + exists (Raised t e). split; [|exact H]. exists n. intros d L. unfold catching. rewrite R, K by exact L. reflexivity.
Qed.
Lemma wp_quiet : forall A (m : exec A) Q E s, wp m Q (fun _ _ => False) s -> wp (quiet m) Q E s.
Proof.
  intros A m Q E s [o [[n R] H]]. destruct o as [t a|t e| |]; try contradiction.
  exists (Returned t a). split; [|exact H]. exists n. intros d L. unfold quiet. rewrite R by exact L. reflexivity.
Qed.
Lemma wp_then : forall m k Q E s,
  wp m (fun t c => match c with CNext => wp k Q E t | _ => Q t c end) E s -> wp (then_ m k) Q E s.
Proof.
  intros m k Q E s H. apply wp_chain. eapply wp_mono; [exact H | | auto].
  intros t [ | | | r] Ht; [exact Ht | | |]; apply wp_ret, Ht.
Qed.
(* The same rules with the rest of the program as a hypothesis: what remains to
   be proven is about one operation, however long the function is. *)
Lemma wp_chain_later : forall A B (m : exec A) (f : A -> exec B) Q E s,
  (forall K : state -> A -> Prop, (forall t a, wp (f a) Q E t -> K t a) -> wp m K E s) -> wp (chain m f) Q E s.
Proof. intros A B m f Q E s H. apply wp_chain, H. auto. Qed.
Lemma wp_then_later : forall m k Q E s,
  (forall K : state -> control -> Prop,
     (forall t c, match c with CNext => wp k Q E t | _ => Q t c end -> K t c) -> wp m K E s) -> wp (then_ m k) Q E s.
Proof. intros m k Q E s H. apply wp_then, H. auto. Qed.
Lemma wp_branch : forall A (b : bool) (m k : exec A) Q E s,
  (b = true -> wp m Q E s) -> (b = false -> wp k Q E s) -> wp (if b then m else k) Q E s.
Proof. intros A [|] m k Q E s H1 H2; auto. Qed.
Lemma wp_branch_not : forall A (b : bool) (m k : exec A) Q E s,
  wp (if b then k else m) Q E s -> wp (if negb b then m else k) Q E s.
Proof. intros A [|] m k Q E s H; exact H. Qed.
Lemma wp_branch_both : forall A (b c d : bool) (m k : exec A) Q E s,
  wp (if b then if c then m else k else if d then m else k) Q E s -> wp (if (if b then c else d) then m else k) Q E s.
Proof. intros A [|] c d m k Q E s H; exact H. Qed.
Lemma wp_destroying : forall A d (m : exec A) Q E s,
  wp m (fun t x => wp d (fun u _ => Q u x) (fun _ _ => False) t)
       (fun t e => wp d (fun u _ => E u e) (fun _ _ => False) t) s -> wp (destroying d m) Q E s.
Proof.
  intros A last m Q E s [o [[n R] H]]. destruct o as [t x|t e| |]; try contradiction;
    destruct H as [[u [] | u e' | | ] [[n' R'] H]]; try contradiction.
  - exists (Returned u x). split; [|exact H]. exists (Nat.max n n'). intros d L. unfold destroying. rewrite R, R' by lia. reflexivity.
  - exists (Raised u e). split; [|exact H]. exists (Nat.max n n'). intros d L. unfold destroying. rewrite R, R' by lia. reflexivity.
Qed.

(* The cell of an object that lives for the time of k is the newest again. *)
Definition popping {A} (a : nat) (Q : state -> A -> Prop) : state -> A -> Prop := fun t x =>
  match memory t with (b, _) :: m => a = b /\ Q (State m (next t)) x | [] => False end.
Lemma wp_cell : forall A v (k : place -> exec A) Q E M n,
  wp (k (at_cell n)) (popping n Q) (popping n E) (State ((n, Cell 0 v) :: M) (S n)) -> wp (with_cell v k) Q E (State M n).
Proof.
  intros A v k Q E M n [o [[n0 R] H]]. unfold popping in H.
  destruct o as [[m u] x | [m u] e | | ]; try contradiction; cbn [memory next] in H;
    destruct m as [|[b c] m]; try contradiction; destruct H as [<- H].
  - exists (Returned (State m u) x). split; [|exact H]. exists n0. intros d L. unfold with_cell, release. cbn [next memory].
    rewrite R by exact L. cbn [next memory]. rewrite Nat.eqb_refl. reflexivity.
  - exists (Raised (State m u) e). split; [|exact H]. exists n0. intros d L. unfold with_cell, release. cbn [next memory].
    rewrite R by exact L. cbn [next memory]. rewrite Nat.eqb_refl. reflexivity.
Qed.

(* What a store says about a place. *)
Definition below (n : nat) (M : heap) : Prop := forall a c, lookup a M = Some c -> a < n.
Definition extends (M M' : heap) : Prop := forall a c, lookup a M = Some c -> lookup a M' = Some c.

Lemma below_nil : forall n, below n [].
Proof. intros n a c H. discriminate H. Qed.
Lemma below_cons : forall n a c M, below n M -> a < n -> below n ((a, c) :: M).
Proof.
  intros n a c M H L b d E. cbn in E. destruct (Nat.eqb_spec b a); [subst; exact L | exact (H _ _ E)].
Qed.
Lemma below_later : forall n n' M, below n M -> n <= n' -> below n' M.
Proof. intros n n' M H L a c E. specialize (H a c E). lia. Qed.
Lemma extends_refl : forall M, extends M M.
Proof. intros M a c H. exact H. Qed.
Lemma extends_trans : forall M M' M'', extends M M' -> extends M' M'' -> extends M M''.
Proof. unfold extends. auto. Qed.
Lemma extends_cons : forall M M' a c n, extends M M' -> below n M -> n <= a -> extends M ((a, c) :: M').
Proof.
  intros M M' a c n H B L b d E. cbn. destruct (Nat.eqb_spec b a) as [->|]; [|auto].
  specialize (B _ _ E). lia.
Qed.

Lemma fetch_extends : forall M M' p v, fetch M p = Some v -> extends M M' -> fetch M' p = Some v.
Proof.
  unfold fetch. intros M M' p v H X. destruct (lookup (root p) M) eqn:E; [|discriminate].
  rewrite (X _ _ E). exact H.
Qed.
Lemma fetch_root : forall M n p v, fetch M p = Some v -> below n M -> root p < n.
Proof. unfold fetch. intros M n p v H B. destruct (lookup (root p) M) eqn:E; [eauto | discriminate]. Qed.
Lemma fetch_here : forall a g v q M, fetch ((a, Cell g v) :: M) (Place a None q) = path_get q v.
Proof. intros. unfold fetch. cbn. rewrite Nat.eqb_refl. reflexivity. Qed.
Lemma fetch_here_at : forall a g v q M, fetch ((a, Cell g v) :: M) (Place a (Some g) q) = path_get q v.
Proof. intros. unfold fetch, current. cbn. rewrite !Nat.eqb_refl. reflexivity. Qed.
Lemma fetch_there : forall a c M p, root p <> a -> fetch ((a, c) :: M) p = fetch M p.
Proof. intros a c M p H. unfold fetch. cbn. destruct (Nat.eqb_spec (root p) a); congruence. Qed.

Lemma path_get_app : forall p q v, path_get (p ++ q) v = match path_get p v with Some w => path_get q w | None => None end.
Proof.
  induction p as [|st p IH]; intros q v; [reflexivity|]. cbn. destruct (step_get st v); [apply IH | reflexivity].
Qed.
Lemma fetch_member : forall M p f v w,
  fetch M p = Some v -> step_get (PField f) v = Some w -> fetch M (member p f) = Some w.
Proof.
  unfold fetch, member, current. intros M p f v w H G. cbn [root version path].
  destruct (lookup (root p) M) as [c|]; [|discriminate].
  destruct (match version p with Some g => Nat.eqb g (generation c) | None => true end); [|discriminate].
  rewrite path_get_app, H. cbn [path_get]. rewrite G. reflexivity.
Qed.
Lemma fetch_extend : forall M p st v w c,
  lookup (root p) M = Some c -> fetch M p = Some v -> step_get st v = Some w ->
  fetch M (extend (generation c) p st) = Some w.
Proof.
  unfold fetch, extend, current. intros M p st v w c L H G. cbn [root version path]. rewrite L in *.
  destruct (version p) as [g|] eqn:V.
  - destruct (Nat.eqb g (generation c)) eqn:Eg; [|discriminate].
    replace (if is_dynamic st then Some g else Some g) with (Some g) by (destruct (is_dynamic st); reflexivity).
    rewrite Eg, path_get_app, H. cbn [path_get]. rewrite G. reflexivity.
  - destruct (is_dynamic st); rewrite ?Nat.eqb_refl, path_get_app, H; cbn [path_get]; rewrite G; reflexivity.
Qed.

(* The store. *)
Definition proper (v : value) : bool := match v with VMoved | VUninit _ => false | _ => true end.
Lemma wp_load : forall p v (Q : state -> value -> Prop) E s,
  fetch (memory s) p = Some v -> proper v = true -> Q s v -> wp (load p) Q E s.
Proof.
  intros p v Q E s F P H. apply (wp_now _ _ s v); [|exact H]. intros d. unfold load. rewrite F. destruct v; try discriminate; reflexivity.
Qed.
Lemma wp_peek : forall p v (Q : state -> value -> Prop) E s, fetch (memory s) p = Some v -> Q s v -> wp (peek p) Q E s.
Proof. intros p v Q E s F H. apply (wp_now _ _ s v); [|exact H]. intros d. unfold peek. rewrite F. reflexivity. Qed.
Lemma wp_store : forall b p v M' (Q : state -> unit -> Prop) E M n,
  assign b M p v = Some M' -> Q (State M' n) tt -> wp (store b p v) Q E (State M n).
Proof.
  intros b p v M' Q E M n A H. apply (wp_now _ _ (State M' n) tt); [|exact H]. intros d. unfold store. cbn [memory next]. rewrite A. reflexivity.
Qed.
Lemma wp_part_at : forall p st c (Q : state -> place -> Prop) E s,
  lookup (root p) (memory s) = Some c -> current p c = true -> Q s (extend (generation c) p st) -> wp (part p st) Q E s.
Proof.
  intros p st c Q E s L C H. apply (wp_now _ _ s (extend (generation c) p st)); [|exact H]. intros d. unfold part. rewrite L, C. reflexivity.
Qed.
(* A part of a caller's object is again a place known by what it reads. *)
Lemma wp_part : forall M p st v w (Q : state -> place -> Prop) E s,
  fetch M p = Some v -> extends M (memory s) -> step_get st v = Some w ->
  (forall q, fetch M q = Some w -> root q = root p -> Q s q) -> wp (part p st) Q E s.
Proof.
  intros M p st v w Q E s H X G K. unfold fetch in H. destruct (lookup (root p) M) as [c|] eqn:L; [|discriminate].
  destruct (current p c) eqn:C; [|discriminate].
  apply (wp_part_at p st c); [exact (X _ _ L) | exact C |].
  apply K; [|reflexivity]. eapply fetch_extend; eauto. unfold fetch. rewrite L, C. exact H.
Qed.
(* A part whose content is not looked at. *)
Lemma wp_part_any : forall M p st v (Q : state -> place -> Prop) E s,
  fetch M p = Some v -> extends M (memory s) ->
  (forall g, Q s (extend g p st)) -> wp (part p st) Q E s.
Proof.
  intros M p st v Q E s H X K. unfold fetch in H. destruct (lookup (root p) M) as [c|] eqn:L; [|discriminate].
  destruct (current p c) eqn:C; [|discriminate]. apply (wp_part_at p st c); auto.
Qed.

Lemma assign_here : forall b a g v q w v' M,
  path_set q w v = Some v' ->
  assign b ((a, Cell g v) :: M) (Place a None q) w = Some ((a, Cell (if b then S g else g) v') :: M).
Proof. intros b a g v q w v' M H. unfold assign. cbn [root lookup]. rewrite Nat.eqb_refl. cbn [current version path contents generation]. rewrite H. cbn [update]. rewrite Nat.eqb_refl. reflexivity. Qed.
Lemma assign_here_at : forall b a g v q w v' M,
  path_set q w v = Some v' ->
  assign b ((a, Cell g v) :: M) (Place a (Some g) q) w = Some ((a, Cell (if b then S g else g) v') :: M).
Proof.
  intros b a g v q w v' M H. unfold assign, current. cbn [root lookup]. rewrite Nat.eqb_refl. cbn [version path contents generation].
  rewrite Nat.eqb_refl, H. cbn [update]. rewrite Nat.eqb_refl. reflexivity.
Qed.
Lemma assign_there : forall b a c M M' p w,
  root p <> a -> assign b M p w = Some M' -> assign b ((a, c) :: M) p w = Some ((a, c) :: M').
Proof.
  intros b a c M M' p w N H. unfold assign in *. cbn [lookup]. destruct (Nat.eqb_spec (root p) a) as [|Na]; [contradiction|].
  destruct (lookup (root p) M); [|discriminate]. destruct (current p c0); [|discriminate].
  destruct (path_set (path p) w (contents c0)); [|discriminate].
  injection H as <-. cbn [update]. apply Nat.eqb_neq in Na. rewrite Na. reflexivity.
Qed.

(* Allocation and copies. *)
(* The exceptions of a library operation that gets no storage. *)
Definition only_allocation (e : exception_kind) : Prop := storage_failure e = true.
Lemma wp_acquire_held : forall refuse ds (Q : state -> unit -> Prop) (E : state -> exception_kind -> Prop) M n,
  (Forall (held refuse) ds -> Q (State M (S n)) tt) -> (forall x, only_allocation x -> E (State M (S n)) x) ->
  wp (acquire refuse ds) Q E (State M n).
Proof.
  intros refuse ds Q E M n HQ HE. destruct (serve refuse n 0 ds) as [e|] eqn:R.
  - apply (wp_now_raises _ _ (State M (S n)) e); [|exact (HE e (serve_kind _ _ _ _ _ R))].
    intros d. unfold acquire. cbn [memory next]. rewrite R. reflexivity.
  - apply (wp_now _ _ (State M (S n)) tt); [|exact (HQ (serve_held _ _ _ _ R))].
    intros d. unfold acquire. cbn [memory next]. rewrite R. reflexivity.
Qed.
Lemma wp_acquire : forall refuse ds (Q : state -> unit -> Prop) (E : state -> exception_kind -> Prop) M n,
  Q (State M (S n)) tt -> (forall x, only_allocation x -> E (State M (S n)) x) -> wp (acquire refuse ds) Q E (State M n).
Proof. intros refuse ds Q E M n HQ. apply wp_acquire_held. intros _. exact HQ. Qed.
(* A vector that got one more element is no longer than a distance. *)
Lemma wp_append_room : forall refuse t m (Q : state -> unit -> Prop) (E : state -> exception_kind -> Prop) M n,
  ((Z.of_nat m < 2 ^ 63)%Z -> Q (State M (S n)) tt) -> (forall x, only_allocation x -> E (State M (S n)) x) ->
  wp (acquire refuse [Append t m]) Q E (State M n).
Proof.
  intros refuse t m Q E M n HQ. apply wp_acquire_held. intros H. apply HQ. apply Forall_inv in H. cbn [held] in H.
  apply existing_distance in H. unfold difference_max, size_bits in H. change (2 ^ 63)%Z with (2 ^ (64 - 1))%Z. lia.
Qed.
Lemma wp_copy : forall refuse v (Q : state -> value -> Prop) (E : state -> exception_kind -> Prop) M n,
  copying v = CopyOk -> Q (State M n) v -> Q (State M (S n)) v -> (forall x, only_allocation x -> E (State M (S n)) x) ->
  wp (copy refuse v) Q E (State M n).
Proof.
  intros refuse v Q E M n C H0 H1 HE. unfold copy. rewrite C. destruct (owns_storage v); [|returns_by H0].
  apply wp_chain, wp_acquire; [returns_by H1 | exact HE].
Qed.

(* Loops. I k holds at every test of the condition that at most k more turns
   can follow. *)
Lemma wp_repeat : forall (I : nat -> state -> Prop) condition body step Q E k s,
  I k s ->
  (forall k s, I k s -> wp condition (fun t (go : bool) =>
     if go then wp body (fun u (c : control) => match c with
       | CBreak => Q u CNext
       | CReturn r => Q u (CReturn r)
       | CNext | CContinue => wp step (fun v _ => exists k', k' < k /\ I k' v) E u end) E t
     else Q t CNext) E s) ->
  wp (repeat condition body step) Q E s.
Proof.
  intros I condition body step Q E k s H Hstep.
  enough (G : exists o, (exists n, forall turns d, n <= turns -> n <= d -> repeat_at turns condition body step d s = Some o)
                        /\ match o with Returned t a => Q t a | Raised t e => E t e | Undefined | Terminated => False end).
  { destruct G as [o [[n R] P]]. exists o. split; [|exact P]. exists n. intros d L. apply R; exact L. }
  revert s H. induction k as [k IH] using (well_founded_induction lt_wf). intros s H.
  destruct (Hstep k s H) as [o [[n1 R1] P1]]. destruct o as [t go|t e| |]; try contradiction.
  2: { exists (Raised t e). split; [|exact P1]. exists (S n1). intros [|turns] d L1 L2; [lia|]. cbn [repeat_at]. unfold chain at 1. rewrite R1 by lia. reflexivity. }
  destruct go.
  2: { exists (Returned t CNext). split; [|exact P1]. exists (S n1). intros [|turns] d L1 L2; [lia|]. cbn [repeat_at]. unfold chain at 1. rewrite R1 by lia. reflexivity. }
  destruct P1 as [o [[n2 R2] P2]]. destruct o as [u c|u e| |]; try contradiction.
  2: { exists (Raised u e). split; [|exact P2]. exists (S (Nat.max n1 n2)). intros [|turns] d L1 L2; [lia|]. cbn [repeat_at]. unfold chain at 1. rewrite R1 by lia.
       unfold chain at 1. rewrite R2 by lia. reflexivity. }
  assert (Next : wp step (fun v _ => exists k', k' < k /\ I k' v) E u ->
    exists o, (exists n, forall turns d, n <= turns -> n <= d -> chain step (fun _ => repeat_at turns condition body step) d u = Some o)
              /\ match o with Returned t a => Q t a | Raised t e => E t e | Undefined | Terminated => False end).
  { intros [o [[n3 R3] P3]]. destruct o as [v c'|v e| |]; try contradiction.
    - destruct P3 as [k' [Lk Ik]]. destruct (IH k' Lk v Ik) as [o [[n4 R4] P4]]. exists o. split; [|exact P4].
      exists (Nat.max n3 n4). intros turns d L1 L2. unfold chain. rewrite R3 by lia. apply R4; lia.
    - exists (Raised v e). split; [|exact P3]. exists n3. intros turns d L1 L2. unfold chain. rewrite R3 by lia. reflexivity. }
  destruct c as [| | |r].
  - destruct (Next P2) as [o [[n3 R3] P3]]. exists o. split; [|exact P3]. exists (S (Nat.max (Nat.max n1 n2) n3)).
    intros [|turns] d L1 L2; [lia|]. cbn [repeat_at]. unfold chain at 1. rewrite R1 by lia. unfold chain at 1. rewrite R2 by lia. apply R3; lia.
  - exists (Returned u CNext). split; [|exact P2]. exists (S (Nat.max n1 n2)).
    intros [|turns] d L1 L2; [lia|]. cbn [repeat_at]. unfold chain at 1. rewrite R1 by lia. unfold chain at 1. rewrite R2 by lia. reflexivity.
  - destruct (Next P2) as [o [[n3 R3] P3]]. exists o. split; [|exact P3]. exists (S (Nat.max (Nat.max n1 n2) n3)).
    intros [|turns] d L1 L2; [lia|]. cbn [repeat_at]. unfold chain at 1. rewrite R1 by lia. unfold chain at 1. rewrite R2 by lia. apply R3; lia.
  - exists (Returned u (CReturn r)). split; [|exact P2]. exists (S (Nat.max n1 n2)).
    intros [|turns] d L1 L2; [lia|]. cbn [repeat_at]. unfold chain at 1. rewrite R1 by lia. unfold chain at 1. rewrite R2 by lia. reflexivity.
Qed.
Lemma wp_for_each : forall (I : nat -> state -> Prop) ps body Q E s,
  I 0 s ->
  (forall i p s, nth_error ps i = Some p -> I i s -> wp (body p) (fun u (c : control) => match c with
       | CBreak => Q u CNext
       | CReturn r => Q u (CReturn r)
       | CNext | CContinue => I (S i) u end) E s) ->
  (forall s, I (List.length ps) s -> Q s CNext) ->
  wp (for_each ps body) Q E s.
Proof.
  intros I ps body Q E s H Hbody Hend.
  assert (G : forall rest done s, ps = done ++ rest -> I (List.length done) s -> wp (for_each rest body) Q E s).
  { induction rest as [|p rest IH]; intros done t Eps Ht.
    - apply wp_ret, Hend. rewrite Eps, app_nil_r. exact Ht.
    - cbn [for_each]. apply wp_chain. eapply wp_mono; [apply (Hbody (List.length done) p); [|exact Ht] | | auto].
      + rewrite Eps, nth_error_app2, Nat.sub_diag by lia. reflexivity.
      + intros u [ | | | r] Hu; try (apply wp_ret; exact Hu);
          (apply (IH (done ++ [p])); [rewrite Eps, <- app_assoc; reflexivity |
            rewrite length_app, Nat.add_comm; exact Hu]). }
  exact (G ps [] s eq_refl H).
Qed.

(* Functions that leave their caller's store as it was: what one returns and
   which exceptions it may throw. *)
Definition returns {A} (M : heap) (n : nat) (P : A -> Prop) : state -> A -> Prop :=
  fun t a => memory t = M /\ n <= next t /\ P a.
Definition pure {A} (m : exec A) (M : heap) (n : nat) (P : A -> Prop) (X : exception_kind -> Prop) : Prop :=
  wp m (returns M n P) (returns M n X) (State M n).
Definition nothing (_ : exception_kind) : Prop := False.

Lemma wp_pure : forall A (m : exec A) M n P X (Q : state -> A -> Prop) (E : state -> exception_kind -> Prop),
  pure m M n P X ->
  (forall n' a, n <= n' -> P a -> Q (State M n') a) ->
  (forall n' e, n <= n' -> X e -> E (State M n') e) -> wp m Q E (State M n).
Proof.
  intros A m M n P X Q E H HQ HE. eapply wp_mono; [exact H | |]; intros [M' n'] a [HM [Hn Ha]]; cbn in *; subst; auto.
Qed.

(* Arguments: an rvalue is its own object, an lvalue shows the object. *)
Definition gives (M : heap) (r : rv) (v : value) : Prop :=
  match r with RVal w => w = v | RLoc p => fetch M p = Some v | RMove _ => False end.
Lemma gives_extends : forall M M' r v, gives M r v -> extends M M' -> gives M' r v.
Proof. intros M M' [w|p|p] v H X; cbn in *; [exact H | eapply fetch_extends; eauto | exact H]. Qed.

Lemma wp_read : forall M r v (Q : state -> value -> Prop) E s,
  gives M r v -> extends M (memory s) -> proper v = true -> Q s v -> wp (read r) Q E s.
Proof.
  intros M [w|p|p] v Q E s G X P H; cbn in G; [subst; returns_by H | | contradiction].
  eapply wp_load; [eapply fetch_extends; eauto | exact P | returns_by H].
Qed.

(* A reference parameter. Its argument is the caller's object or a temporary,
   which lives until the call returns; either way the body sees a place. *)
Definition plain (v : value) : bool := match v with VInit _ | VInt _ _ | VMoved => false | _ => true end.
Lemma pure_bind_reference : forall A refuse layout t r v (k : place -> exec A) M n P X,
  below n M -> gives M r v -> initialize refuse layout t v = ret v ->
  (t = RAny \/ has_type t v = true) ->
  (forall M' p n', below n' M' -> n <= n' -> extends M M' -> fetch M' p = Some v -> pure (k p) M' n' P X) ->
  pure (bind_reference refuse layout t r k) M n P X.
Proof.
  intros A refuse layout t r v k M n P X B G I T K. destruct r as [w|p|p]; cbn in G.
  - subst w. unfold bind_reference. rewrite I. apply wp_chain_ret, wp_cell.
    eapply wp_mono; [apply (K ((n, Cell 0 v) :: M) (at_cell n) (S n)) | |].
    + apply below_cons; [eapply below_later; eauto | lia].
    + lia.
    + eapply extends_cons; eauto using extends_refl.
    + apply fetch_here.
    + intros [m u] x [Em [Hu Hx]]. cbn in *. subst. cbn. repeat split; [cbn; lia | exact Hx].
    + intros [m u] x [Em [Hu Hx]]. cbn in *. subst. cbn. repeat split; [cbn; lia | exact Hx].
  - assert (H : pure (k p) M n P X) by (apply K; auto using extends_refl).
    unfold pure, bind_reference. destruct T as [->|T]; [returns_by H|].
    assert (Hp : wp (chain (peek p) (fun v0 => if has_type t v0 || match v0 with VMoved => true | _ => false end
                                            then k p else undefined)) (returns M n P) (returns M n X) (State M n)).
    { apply wp_chain. eapply wp_peek; [exact G|]. rewrite T. returns_by H. }
    destruct t; try exact Hp; returns_by H.
  - contradiction.
Qed.
(* A local that is never assigned to can be treated the same way. *)
Lemma pure_cell : forall A v (k : place -> exec A) M n P X,
  below n M ->
  (forall M' p n', below n' M' -> n <= n' -> extends M M' -> fetch M' p = Some v -> pure (k p) M' n' P X) ->
  pure (with_cell v k) M n P X.
Proof.
  intros A v k M n P X B K. apply wp_cell. eapply wp_mono; [apply (K ((n, Cell 0 v) :: M) (at_cell n) (S n)) | |].
  - apply below_cons; [eapply below_later; eauto | lia].
  - lia.
  - eapply extends_cons; eauto using extends_refl.
  - apply fetch_here.
  - intros [m u] x [Em [Hu Hx]]. cbn in *. subst. cbn. repeat split; [cbn; lia | exact Hx].
  - intros [m u] x [Em [Hu Hx]]. cbn in *. subst. cbn. repeat split; [cbn; lia | exact Hx].
Qed.
Lemma pure_weaken : forall A (m : exec A) M n (P P' : A -> Prop) (X X' : exception_kind -> Prop),
  pure m M n P X -> (forall a, P a -> P' a) -> (forall e, X e -> X' e) -> pure m M n P' X'.
Proof.
  intros A m M n P P' X X' H HP HX. eapply wp_mono; [returns_by H | |]; intros t a [H1 [H2 H3]]; repeat split; auto.
Qed.

(* Integers. *)
Definition lowest (k : ikind) : Z :=
  match k with KBool | KU _ | KLiteral => 0 | KChar => -128 | KI b => - 2 ^ (b - 1) end%Z.
Definition highest (k : ikind) : Z :=
  match k with KBool => 1 | KChar => 127 | KI b => 2 ^ (b - 1) - 1 | KU b => 2 ^ b - 1 | KLiteral => 127 end%Z.
Lemma in_range : forall k z, (lowest k <= z <= highest k)%Z -> in_kind k z = true.
Proof.
  intros k z H. destruct k; cbn [lowest highest in_kind] in *; apply andb_true_intro; split;
    rewrite ?Z.leb_le, ?Z.ltb_lt; lia.
Qed.
Lemma in_kind_range : forall k z, in_kind k z = true -> (lowest k <= z <= highest k)%Z.
Proof.
  intros k z H. destruct k; cbn [lowest highest in_kind] in *; apply andb_prop in H as [H1 H2];
    rewrite ?Z.leb_le, ?Z.ltb_lt in *; lia.
Qed.

Definition exact_result (op : binop) (x y : Z) : option Z :=
  match op with BAdd => Some (x + y) | BSub => Some (x - y) | BMul => Some (x * y)
              | BDiv => if y =? 0 then None else Some (Z.quot x y)
              | BRem => if y =? 0 then None else Some (Z.rem x y)
              | BAnd => Some (Z.land x y) | BOr => Some (Z.lor x y) | BXor => Some (Z.lxor x y)
              | _ => None end%Z.
(* Operands that keep their value in the common type, and a result of it. *)
Lemma arith_exact : forall op k x l y c z,
  both k l = Some c -> in_kind c x = true -> in_kind c y = true ->
  exact_result op x y = Some z -> in_kind c z = true ->
  (op = BRem -> in_kind c (Z.quot x y) = true) ->
  arith op k x l y = Some (c, z).
Proof.
  intros op k x l y c z Hc Hx Hy Hz Hr Hq. unfold arith. rewrite Hc.
  destruct op; cbn [exact_result] in Hz; try discriminate; cbv zeta;
    rewrite (convert_in_kind c x Hx), (convert_in_kind c y Hy);
    try (destruct (Z.eqb y 0); [discriminate|]); injection Hz as <-;
    rewrite ?(represent_in_kind _ _ (Hq eq_refl)); now apply represent_in_kind.
Qed.
(* An unsigned result wraps. *)
Lemma modular_wraps : forall b z, (0 <= b)%Z -> (if in_kind (KU b) z then z else modular b z) = (z mod 2 ^ b)%Z.
Proof.
  intros b z Hb. destruct (in_kind (KU b) z) eqn:E; [|reflexivity].
  cbn [in_kind] in E. apply andb_prop in E as [E1 E2]. rewrite Z.leb_le in E1. rewrite Z.ltb_lt in E2.
  symmetry. apply Z.mod_small. lia.
Qed.
Lemma arith_wraps : forall op k x l y b z z',
  both k l = Some (KU b) -> (0 <= b)%Z -> in_kind (KU b) x = true -> in_kind (KU b) y = true ->
  exact_result op x y = Some z -> op <> BRem ->
  (z mod 2 ^ b)%Z = z' -> arith op k x l y = Some (KU b, z').
Proof.
  intros op k x l y b z z' Hc Hb Hx Hy Hz Hn <-. rewrite <- modular_wraps by exact Hb. unfold arith. rewrite Hc.
  destruct op; cbn [exact_result] in Hz; try discriminate; try congruence; cbv zeta;
    rewrite (convert_in_kind _ x Hx), (convert_in_kind _ y Hy);
    try (destruct (Z.eqb y 0); [discriminate|]); injection Hz as <-; reflexivity.
Qed.
Definition comparison_result (op : binop) (x y : Z) : option bool :=
  match op with BEq => Some (x =? y) | BNe => Some (negb (x =? y)) | BLt => Some (x <? y) | BLe => Some (x <=? y)
              | BGt => Some (y <? x) | BGe => Some (y <=? x) | _ => None end%Z.
Lemma arith_compares : forall op k x l y c b,
  both k l = Some c -> in_kind c x = true -> in_kind c y = true ->
  comparison_result op x y = Some b -> arith op k x l y = Some (KBool, Z.b2z b).
Proof.
  intros op k x l y c b Hc Hx Hy Hb. unfold arith. rewrite Hc.
  destruct op; cbn [comparison_result] in Hb; try discriminate; cbv zeta;
    rewrite (convert_in_kind _ x Hx), (convert_in_kind _ y Hy); injection Hb as <-; reflexivity.
Qed.
(* Masks and unions of unsigned words are words. *)
Lemma bits_in_kind : forall b x y, (0 <= b)%Z -> in_kind (KU b) x = true -> in_kind (KU b) y = true ->
  in_kind (KU b) (Z.land x y) = true /\ in_kind (KU b) (Z.lor x y) = true /\ in_kind (KU b) (Z.lxor x y) = true.
Proof.
  intros b x y Hb Hx Hy. apply in_kind_range in Hx, Hy. cbn [lowest highest] in Hx, Hy.
  assert (T : forall z i, (0 <= z <= 2 ^ b - 1)%Z -> (b <= i)%Z -> Z.testbit z i = false).
  { intros z i Hz Hi. destruct (Z.eq_dec z 0) as [->|]; [apply Z.testbit_0_l|]. apply Z.bits_above_log2; [lia|].
    apply Z.lt_le_trans with b; [|exact Hi]. apply Z.log2_lt_pow2; lia. }
  assert (R : forall z, (0 <= z)%Z -> (forall i, (b <= i)%Z -> Z.testbit z i = false) -> in_kind (KU b) z = true).
  { intros z Hz Hi. apply in_range. cbn [lowest highest]. split; [exact Hz|].
    destruct (Z.eq_dec z 0) as [->|]; [pose proof (Z.pow_pos_nonneg 2 b); lia|].
    enough (z < 2 ^ b)%Z by lia. apply Z.log2_lt_pow2; [lia|]. destruct (Z.lt_ge_cases (Z.log2 z) b) as [|G]; [assumption|].
    specialize (Hi _ G). rewrite Z.bit_log2 in Hi by lia. discriminate. }
  repeat split; apply R;
    try (apply Z.land_nonneg; lia); try (apply Z.lor_nonneg; lia); try (apply Z.lxor_nonneg; lia);
    intros i Hi; rewrite ?Z.land_spec, ?Z.lor_spec, ?Z.lxor_spec, (T x i), (T y i) by lia; reflexivity.
Qed.
Lemma arith_bitwise : forall op k x l y b z,
  both k l = Some (KU b) -> (0 <= b)%Z -> in_kind (KU b) x = true -> in_kind (KU b) y = true ->
  match op with BAnd | BOr | BXor => True | _ => False end -> exact_result op x y = Some z ->
  arith op k x l y = Some (KU b, z).
Proof.
  intros op k x l y b z Hc Hb Hx Hy Ho Hz. destruct (bits_in_kind b x y Hb Hx Hy) as [A [O X]].
  destruct op; try contradiction; cbn [exact_result] in Hz; injection Hz as <-;
    (eapply arith_exact; [exact Hc | exact Hx | exact Hy | reflexivity | assumption | discriminate]).
Qed.
Lemma arith_shift_left : forall k x l y a b z,
  promote k = Some a -> promote l = Some b -> shift_count a y = true -> (x * 2 ^ y)%Z = z -> in_kind a z = true ->
  arith BShl k x l y = Some (a, z).
Proof.
  intros k x l y a b z Ha Hb Hs Hz Hr. unfold arith. rewrite Ha, Hb, Hs. cbv zeta.
  assert (0 <= y)%Z by (destruct a; try discriminate Hs; cbn in Hs; apply andb_prop in Hs as [Hs _]; lia).
  rewrite Z.shiftl_mul_pow2, Hz, convert_in_kind; auto.
Qed.
Lemma arith_shift_left_wraps : forall k x l y c b z,
  promote k = Some (KU c) -> promote l = Some b -> shift_count (KU c) y = true -> ((x * 2 ^ y) mod 2 ^ c)%Z = z ->
  arith BShl k x l y = Some (KU c, z).
Proof.
  intros k x l y c b z Ha Hb Hs Hz. unfold arith. rewrite Ha, Hb, Hs. cbv zeta.
  cbn [shift_count] in Hs. apply andb_prop in Hs as [H1 H2]. rewrite Z.leb_le in H1. rewrite Z.ltb_lt in H2.
  rewrite Z.shiftl_mul_pow2 by lia. subst z. f_equal. f_equal. apply modular_wraps. lia.
Qed.

Lemma quotient_bounds : forall x y, (0 <= x)%Z -> (0 < y)%Z -> (0 <= x / y <= x)%Z.
Proof. intros x y Hx Hy. split; [apply Z.div_pos; lia|]. apply Z.div_le_upper_bound; nia. Qed.
Lemma arith_divides : forall op k x l y b,
  both k l = Some (KU b) -> in_kind (KU b) x = true -> in_kind (KU b) y = true -> y <> 0%Z ->
  match op with BDiv | BRem => True | _ => False end ->
  arith op k x l y = Some (KU b, match op with BDiv => x / y | _ => x mod y end)%Z.
Proof.
  intros op k x l y b Hc Hx Hy N Ho. pose proof (in_kind_range _ _ Hx) as Rx. pose proof (in_kind_range _ _ Hy) as Ry.
  cbn [lowest highest] in Rx, Ry.
  assert (Q : in_kind (KU b) (x / y)%Z = true).
  { apply in_range. cbn [lowest highest]. split; [apply Z.div_pos; lia|]. apply Z.le_trans with x; [|lia].
    apply Z.div_le_upper_bound; nia. }
  assert (R : in_kind (KU b) (x mod y)%Z = true).
  { apply in_range. cbn [lowest highest]. pose proof (Z.mod_pos_bound x y). lia. }
  assert (Ez : (y =? 0)%Z = false) by (apply Z.eqb_neq; exact N).
  destruct op; try contradiction; (eapply arith_exact; [exact Hc | exact Hx | exact Hy | cbn [exact_result]; rewrite Ez | | ]).
  - rewrite Z.quot_div_nonneg by lia. reflexivity.
  - exact Q.
  - discriminate.
  - rewrite Z.rem_mod_nonneg by lia. reflexivity.
  - exact R.
  - intros _. rewrite Z.quot_div_nonneg by lia. exact Q.
Qed.
(* A digit above the ones that are zero. *)
Lemma lor_low_power : forall n a, (0 <= n)%Z -> Z.lor (a * 2 ^ n * 2) (2 ^ n) = (a * 2 ^ n * 2 + 2 ^ n)%Z.
Proof.
  intros n a H. apply lor_disjoint. replace (a * 2 ^ n * 2)%Z with (a * 2 ^ (Z.succ n))%Z by (rewrite Z.pow_succ_r by returns_by H; lia).
  apply Z.bits_inj'. intros i Hi. rewrite Z.land_spec, Z.bits_0, Z.pow2_bits_eqb by returns_by H.
  destruct (Z.eqb_spec n i) as [<-|]; [|apply andb_false_r]. rewrite Z.mul_pow2_bits_low by lia. reflexivity.
Qed.
Lemma arith_shift_right : forall k x l y a b,
  promote k = Some a -> promote l = Some b -> shift_count a y = true ->
  arith BShr k x l y = Some (a, (x / 2 ^ y)%Z).
Proof.
  intros k x l y a b Ha Hb Hs. unfold arith. rewrite Ha, Hb, Hs.
  assert (0 <= y)%Z by (destruct a; try discriminate Hs; cbn in Hs; apply andb_prop in Hs as [Hs _]; lia).
  rewrite Z.shiftr_div_pow2 by assumption. reflexivity.
Qed.

Lemma wp_compare_ints : forall refuse op k x l y c b (Q : state -> value -> Prop) E s,
  both k l = Some c -> in_kind c x = true -> in_kind c y = true ->
  comparison_result op x y = Some b -> Q s (VBool b) -> wp (binary refuse op (VInt k x) (VInt l y)) Q E s.
Proof.
  intros refuse op k x l y c b Q E s Hc Hx Hy Hb H.
  assert (A : arith op k x l y = Some (KBool, Z.b2z b)) by (eapply arith_compares; eauto).
  destruct op; cbn [comparison_result] in Hb; try discriminate; unfold binary, equality, integer; try (rewrite A; returns_by H).
  - assert (Ae : arith BEq k x l y = Some (KBool, Z.b2z (x =? y)%Z)) by (eapply arith_compares; eauto).
    rewrite Ae. injection Hb as <-. destruct (x =? y)%Z; returns_by H.
  - assert (Ae : arith BEq k x l y = Some (KBool, Z.b2z (x =? y)%Z)) by (eapply arith_compares; eauto).
    rewrite Ae. injection Hb as <-. destruct (x =? y)%Z; returns_by H.
Qed.
Lemma wp_arith_ints : forall refuse op k x l y c z (Q : state -> value -> Prop) E s,
  arith op k x l y = Some (c, z) -> match op with BEq | BNe | BSpaceship => False | _ => True end ->
  Q s (VInt c z) -> wp (binary refuse op (VInt k x) (VInt l y)) Q E s.
Proof.
  intros refuse op k x l y c z Q E s A O H. destruct op; try contradiction; unfold binary, integer; rewrite A; returns_by H.
Qed.
Lemma wp_bitwise_ints : forall refuse op k x l y b z (Q : state -> value -> Prop) E s,
  both k l = Some (KU b) -> (0 <= b)%Z -> in_kind (KU b) x = true -> in_kind (KU b) y = true ->
  match op with BAnd | BOr | BXor => True | _ => False end -> exact_result op x y = Some z ->
  (in_kind (KU b) z = true -> Q s (VInt (KU b) z)) -> wp (binary refuse op (VInt k x) (VInt l y)) Q E s.
Proof.
  intros refuse op k x l y b z Q E s Hc Hb Hx Hy Ho Hz H.
  eapply wp_arith_ints; [eapply arith_bitwise; eassumption | destruct op; try contradiction; exact I |].
  apply H. destruct (bits_in_kind b x y Hb Hx Hy) as [A [O X]].
  destruct op; try contradiction; cbn [exact_result] in Hz; injection Hz as <-; assumption.
Qed.
(* Equality of values that is memberwise and by value. *)
Definition memberwise (v : value) : bool :=
  match v with VInt _ _ | VPtr _ | VIter _ _ | VOpt _ _ => false | _ => true end.
Lemma wp_equal_values : forall refuse x y b (Q : state -> value -> Prop) E s,
  memberwise x = true -> same_value x y = Some b -> Q s (VBool b) -> wp (binary refuse BEq x y) Q E s.
Proof.
  intros refuse x y b Q E s M H HQ. unfold binary. apply wp_chain.
  destruct x; try discriminate M; cbn [equality]; rewrite H; returns_by HQ.
Qed.
Lemma wp_differ_values : forall refuse x y b (Q : state -> value -> Prop) E s,
  memberwise x = true -> same_value x y = Some b -> Q s (VBool (negb b)) -> wp (binary refuse BNe x y) Q E s.
Proof.
  intros refuse x y b Q E s M H HQ. unfold binary. apply wp_chain.
  destruct x; try discriminate M; cbn [equality]; rewrite H; returns_by HQ.
Qed.
Lemma truthy_bool : forall b, truthy (VBool b) = ret b.
Proof. intros [|]; reflexivity. Qed.
Lemma wp_truthy_bool : forall b (Q : state -> bool -> Prop) E s, Q s b -> wp (truthy (VBool b)) Q E s.
Proof. intros b Q E s H. rewrite truthy_bool. returns_by H. Qed.

(* Taking an argument or an initializer as an object of its own. *)
Lemma pure_later : forall A (m : exec A) M n n' P X,
  n <= n' -> pure m M n' P X -> wp m (returns M n P) (returns M n X) (State M n').
Proof.
  intros A m M n n' P X L H. eapply wp_mono; [returns_by H | |]; intros t a [H1 [H2 H3]]; repeat split; auto; lia.
Qed.
Lemma wp_obtain : forall M refuse r v (Q : state -> value -> Prop) (E : state -> exception_kind -> Prop) N n,
  gives M r v -> extends M N -> proper v = true -> copying v = CopyOk ->
  Q (State N n) v -> Q (State N (S n)) v -> (forall x, only_allocation x -> E (State N (S n)) x) ->
  wp (obtain refuse r) Q E (State N n).
Proof.
  intros M refuse [w|p|p] v Q E N n G X P C H0 H1 HE; cbn in G; [subst; returns_by H0 | | contradiction].
  apply wp_chain. eapply wp_load; [eapply fetch_extends; eauto | exact P |]. apply wp_copy; assumption.
Qed.
Lemma wp_obtain_scalar : forall M refuse r v (Q : state -> value -> Prop) E s,
  gives M r v -> extends M (memory s) -> proper v = true -> is_scalar v = true -> Q s v -> wp (obtain refuse r) Q E s.
Proof.
  intros M refuse [w|p|p] v Q E s G X P C H; cbn in G; [subst; returns_by H | | contradiction].
  apply wp_chain. eapply wp_load; [eapply fetch_extends; eauto | exact P |].
  unfold copy. destruct v; try discriminate C; returns_by H.
Qed.

(* Writing an integer to an integer object converts it to the type there. *)
Lemma wp_store_int : forall layout p k o l z z' (Q : state -> unit -> Prop) E s,
  fetch (memory s) p = Some o -> (o = VUninit k \/ exists y, o = VInt k y) -> convert k z = z' ->
  wp (store false p (VInt k z')) Q E s -> wp (store_converted layout p (VInt l z)) Q E s.
Proof.
  intros layout p k o l z z' Q E s F O C H. unfold store_converted. apply wp_chain. eapply wp_peek; [exact F|].
  apply wp_chain. eapply wp_of_option; [|rewrite <- C in H; returns_by H].
  destruct O as [-> | [y ->]]; reflexivity.
Qed.
Lemma convert_wraps : forall b z, (0 <= b)%Z -> convert (KU b) z = (z mod 2 ^ b)%Z.
Proof. intros b z H. unfold convert. apply modular_wraps. returns_by H. Qed.
(* To a signed type: the value congruent to z in its range. *)
Lemma convert_centers : forall b z, (0 < b)%Z ->
  convert (KI b) z = ((z + 2 ^ (b - 1)) mod 2 ^ b - 2 ^ (b - 1))%Z.
Proof.
  intros b z H. assert (P : (2 ^ b = 2 * 2 ^ (b - 1))%Z) by (rewrite <- Z.pow_succ_r by lia; f_equal; lia).
  assert (Q : (0 < 2 ^ (b - 1))%Z) by (apply Z.pow_pos_nonneg; lia).
  unfold convert. destruct (in_kind (KI b) z) eqn:E.
  - apply in_kind_range in E. cbn [lowest highest] in E. rewrite Z.mod_small; lia.
  - unfold centered. cbv zeta. pose proof (Z.mod_pos_bound z (2 ^ b) ltac:(lia)) as B.
    pose proof (Z.div_mod z (2 ^ b) ltac:(lia)) as D.
    destruct (Z.ltb_spec (z mod 2 ^ b) (2 ^ (b - 1))).
    + rewrite <- (Z.mod_unique (z + 2 ^ (b - 1)) (2 ^ b) (z / 2 ^ b) (z mod 2 ^ b + 2 ^ (b - 1)))%Z; lia.
    + rewrite <- (Z.mod_unique (z + 2 ^ (b - 1)) (2 ^ b) (z / 2 ^ b + 1) (z mod 2 ^ b - 2 ^ (b - 1)))%Z; lia.
Qed.
Lemma wp_differ_bools : forall refuse a b (Q : state -> value -> Prop) E s,
  Q s (VBool (xorb a b)) -> wp (binary refuse BNe (VBool a) (VBool b)) Q E s.
Proof. intros refuse [|] [|] Q E s H; returns_by H. Qed.
Lemma wp_equal_bools : forall refuse a b (Q : state -> value -> Prop) E s,
  Q s (VBool (Bool.eqb a b)) -> wp (binary refuse BEq (VBool a) (VBool b)) Q E s.
Proof. intros refuse [|] [|] Q E s H; returns_by H. Qed.
Lemma mask_modulo : forall b w z, (0 <= w <= b)%Z -> Z.land (z mod 2 ^ b) (1 * 2 ^ w - 1) = (z mod 2 ^ w)%Z.
Proof.
  intros b w z H. replace (1 * 2 ^ w - 1)%Z with (Z.ones w) by (rewrite Z.ones_equiv; lia).
  rewrite Z.land_ones by lia. apply Z.mod_mod_divide. exists (2 ^ (b - w))%Z.
  rewrite <- Z.pow_add_r by lia. f_equal. lia.
Qed.

(* A write must resolve its path in the current generation. Assignment
   cannot bring a dangling place back into existence. *)
Lemma path_set_reads : forall q w v v', path_set q w v = Some v' -> exists u, path_get q v = Some u.
Proof.
  induction q as [|st q IH]; intros w v v' H; [exists v; reflexivity|]. cbn [path_set path_get] in *.
  destruct (step_get st v) as [u|]; [|discriminate]. destruct (path_set q w u) eqn:E; [exact (IH _ _ _ E) | discriminate].
Qed.
Lemma assign_reads : forall b m p w m', assign b m p w = Some m' -> exists u, fetch m p = Some u.
Proof.
  unfold assign, fetch. intros b m p w m' H. destruct (lookup (root p) m); [|discriminate]. destruct (current p c); [|discriminate].
  destruct (path_set (path p) w (contents c)) eqn:E; [exact (path_set_reads _ _ _ _ E) | discriminate].
Qed.

Lemma stale_store_undefined : forall b p v M n d,
  fetch M p = None -> store b p v d (State M n) = Some Undefined.
Proof.
  intros b p v M n d F. unfold store. cbn [memory].
  destruct (assign b M p v) eqn:E; [|reflexivity].
  destruct (assign_reads _ _ _ _ _ E) as [u G]. congruence.
Qed.

(* A temporary vector bound to a span survives the call. Its cell is
   released on both exits and cannot be written through afterwards. *)
Lemma spanned_temporary : forall t xs M n d,
  spanned (RVal (VVec t xs)) read d (State M n) = Some (Returned (State M (S n)) (VVec t xs)).
Proof.
  intros. cbv beta iota zeta delta [spanned with_cell read load fetch current version path path_get contents at_cell memory next root lookup release].
  repeat (rewrite Nat.eqb_refl; cbv beta iota zeta); reflexivity.
Qed.

Lemma spanned_unwind : forall t xs M n d e,
  spanned (RVal (VVec t xs)) (fun _ => @raise rv e) d (State M n) = Some (Raised (State M (S n)) e).
Proof.
  intros. cbv beta iota zeta delta [spanned with_cell raise memory next release]. repeat (rewrite Nat.eqb_refl; cbv beta iota zeta); reflexivity.
Qed.

Lemma spanned_released : forall t xs M n d,
  below n M ->
  spanned (RVal (VVec t xs)) (fun r => ret r) d (State M n) =
    Some (Returned (State M (S n)) (RLoc (at_cell n))) /\
  forall b v, store b (at_cell n) v d (State M (S n)) = Some Undefined.
Proof.
  intros t xs M n d B. split.
  - cbv beta iota zeta delta [spanned with_cell ret memory next release]. repeat (rewrite Nat.eqb_refl; cbv beta iota zeta); reflexivity.
  - intros b v. apply stale_store_undefined. unfold fetch. cbn [root at_cell].
    destruct (lookup n M) eqn:E; [pose proof (B _ _ E); lia | reflexivity].
Qed.
