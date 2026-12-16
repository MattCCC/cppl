(* Changes to objects of a caller, and loops over containers.

   A function that writes to an object it was given by reference leaves the
   store `update a c M`: the cell a has the content c, every other cell is as
   before. Facts about the caller's other objects are kept on a store that
   does not have the cell a, and `extends` carries them over every change. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxLogic.
Import ListNotations.
Local Open Scope exec_scope.

Lemma lookup_update : forall a c b M d, lookup a M = Some d -> lookup b (update a c M) = if Nat.eqb b a then Some c else lookup b M.
Proof.
  intros a c b M d. induction M as [|[x e] M IH]; intros H; [discriminate H|]. cbn [lookup update] in *.
  destruct (Nat.eqb_spec a x) as [->|N].
  - cbn [lookup]. destruct (Nat.eqb b x); reflexivity.
  - cbn [lookup]. rewrite (IH H). destruct (Nat.eqb_spec b x) as [->|]; [|reflexivity].
    destruct (Nat.eqb_spec x a); [congruence | reflexivity].
Qed.
Lemma update_same : forall a c M d, lookup a M = Some d -> lookup a (update a c M) = Some c.
Proof. intros a c M d H. rewrite (lookup_update _ _ _ _ _ H), Nat.eqb_refl. reflexivity. Qed.
Lemma update_other : forall a c b M d, lookup a M = Some d -> b <> a -> lookup b (update a c M) = lookup b M.
Proof. intros a c b M d H N. rewrite (lookup_update _ _ _ _ _ H), (proj2 (Nat.eqb_neq _ _) N). reflexivity. Qed.
Lemma update_update : forall a c d M, update a c (update a d M) = update a c M.
Proof.
  intros a c d M. induction M as [|[x e] M IH]; [reflexivity|]. cbn [update].
  destruct (Nat.eqb_spec a x) as [->|N]; cbn [update]; [rewrite Nat.eqb_refl; reflexivity|].
  rewrite (proj2 (Nat.eqb_neq _ _) N), IH. reflexivity.
Qed.
Lemma update_self : forall a c M, lookup a M = Some c -> update a c M = M.
Proof.
  intros a c M. induction M as [|[x e] M IH]; intros H; [reflexivity|]. cbn [lookup update] in *.
  destruct (Nat.eqb_spec a x) as [->|N]; [congruence | rewrite IH by exact H; reflexivity].
Qed.
Lemma update_cons : forall a c x e M, a <> x -> update a c ((x, e) :: M) = (x, e) :: update a c M.
Proof. intros a c x e M N. cbn [update]. rewrite (proj2 (Nat.eqb_neq _ _) N). reflexivity. Qed.
Lemma update_commutes : forall a b c d M, a <> b -> update a c (update b d M) = update b d (update a c M).
Proof.
  intros a b c d M N. induction M as [|[x e] M IH]; [reflexivity|]. cbn [update].
  destruct (Nat.eqb_spec b x) as [->|Nb], (Nat.eqb_spec a x) as [->|Na]; cbn [update]; try congruence;
    rewrite ?Nat.eqb_refl, ?(proj2 (Nat.eqb_neq _ _) Na), ?(proj2 (Nat.eqb_neq _ _) Nb); try reflexivity.
  rewrite IH. reflexivity.
Qed.

Lemma below_update : forall n a c M, below n M -> below n (update a c M).
Proof.
  intros n a c M H b d E. destruct (lookup a M) as [e|] eqn:L.
  - rewrite (lookup_update _ _ _ _ _ L) in E. destruct (Nat.eqb_spec b a) as [->|]; [exact (H _ _ L) | exact (H _ _ E)].
  - replace (update a c M) with M in E; [exact (H _ _ E)|]. clear - L.
    induction M as [|[x e] M IH]; [reflexivity|]. cbn [lookup update] in *. destruct (Nat.eqb a x); [discriminate|].
    rewrite <- IH by exact L. reflexivity.
Qed.
(* The base store does not have the cell. *)
Lemma extends_update : forall M0 M n a c d, extends M0 M -> below n M0 -> n <= a -> lookup a M = Some d -> extends M0 (update a c M).
Proof.
  intros M0 M n a c d X B L H b e E. rewrite (lookup_update _ _ _ _ _ H). destruct (Nat.eqb_spec b a) as [->|]; [|auto].
  specialize (B _ _ E). lia.
Qed.

Lemma fetch_cell : forall a g v M, lookup a M = Some (Cell g v) -> fetch M (at_cell a) = Some v.
Proof. intros a g v M H. unfold fetch. cbn [root at_cell]. rewrite H. reflexivity. Qed.
Lemma fetch_cell_path : forall a g v q M, lookup a M = Some (Cell g v) -> fetch M (Place a None q) = path_get q v.
Proof. intros a g v q M H. unfold fetch. cbn [root]. rewrite H. reflexivity. Qed.
Lemma assign_cell : forall b a g v q w v' M, lookup a M = Some (Cell g v) -> path_set q w v = Some v' ->
  assign b M (Place a None q) w = Some (update a (Cell (if b then S g else g) v') M).
Proof. intros b a g v q w v' M H E. unfold assign. cbn [root]. rewrite H. cbn [current version path contents generation]. rewrite E. reflexivity. Qed.
Lemma lookup_there : forall a x e M c, lookup a M = Some c -> a <> x -> lookup a ((x, e) :: M) = Some c.
Proof. intros a x e M c H N. cbn [lookup]. rewrite (proj2 (Nat.eqb_neq _ _) N). exact H. Qed.

(* A local object around a computation that changes objects of the caller. *)
Lemma wp_cell_frame : forall A v (k : place -> exec A) Q E M n,
  wp (k (at_cell n)) (fun t x => exists c N, memory t = (n, c) :: N /\ Q (State N (next t)) x)
                     (fun t e => exists c N, memory t = (n, c) :: N /\ E (State N (next t)) e)
     (State ((n, Cell 0 v) :: M) (S n)) -> wp (with_cell v k) Q E (State M n).
Proof.
  intros A v k Q E M n H. apply wp_cell. eapply wp_mono; [exact H | |];
    intros t x [c [N [Et K]]]; unfold popping; rewrite Et; split; auto.
Qed.

(* The places of the elements of a range. *)
Definition elements_at (p : place) (g : nat) (step_of : nat -> step) (count : nat) : list place :=
  map (fun i => Place (root p) (Some (match version p with Some v => v | None => g end)) (path p ++ [step_of i])) (seq 0 count).
Lemma element_place : forall M p f v count vs,
  fetch M p = Some v -> (forall i, is_dynamic (f i) = true) -> List.length vs = count ->
  (forall i w, nth_error vs i = Some w -> step_get (f i) v = Some w) ->
  forall c, lookup (root p) M = Some c ->
  forall i q, nth_error (elements_at p (generation c) f count) i = Some q ->
  exists w, nth_error vs i = Some w /\ fetch M q = Some w /\ root q = root p.
Proof.
  intros M p f v count vs F D L G c Lc i q H. unfold elements_at in H. rewrite nth_error_map in H.
  destruct (nth_error (seq 0 count) i) as [j|] eqn:J; [|discriminate]. injection H as <-.
  assert (i < count) by (rewrite <- (length_seq count 0); apply nth_error_Some; congruence).
  assert (j = i) as ->.
  { rewrite (nth_error_nth' _ 0) in J by (rewrite length_seq; lia). injection J as <-. rewrite seq_nth by lia. lia. }
  destruct (nth_error vs i) as [w|] eqn:W; [|apply nth_error_None in W; lia].
  exists w. split; [reflexivity|]. split; [|reflexivity].
  pose proof (fetch_extend M p (f i) v w c Lc F (G _ _ W)) as E. unfold extend in E. rewrite D in E.
  destruct (version p); exact E.
Qed.

(* for (x : xs): the invariant before the element i. The loop does not change
   the container, so what its elements read is known from the store M. *)
Lemma wp_each_element : forall (I : nat -> state -> Prop) M p t vs body Q E s,
  fetch M p = Some (VVec t vs) -> extends M (memory s) -> I 0 s ->
  (forall i v q s, nth_error vs i = Some v -> fetch M q = Some v -> root q = root p -> I i s ->
     wp (body q) (fun u (c : control) => match c with
       | CBreak => Q u CNext | CReturn r => Q u (CReturn r) | CNext | CContinue => I (S i) u end) E s) ->
  (forall s, I (List.length vs) s -> Q s CNext) ->
  wp (ps <- elements (RLoc p) ; for_each ps body) Q E s.
Proof.
  intros I M p t vs body Q E s F X H0 Hbody Hend. apply wp_chain. unfold elements.
  apply wp_chain. eapply wp_load; [eapply fetch_extends; eauto | reflexivity |].
  assert (L : exists c, lookup (root p) M = Some c /\ current p c = true).
  { unfold fetch in F. destruct (lookup (root p) M) as [c|]; [|discriminate]. exists c. split; [reflexivity|].
    destruct (current p c); [reflexivity | discriminate]. }
  destruct L as [c [Lc Cc]].
  apply wp_chain. eapply wp_part_at; [exact (X _ _ Lc) | exact Cc |]. apply wp_ret.
  assert (Eq : map (fun i => Place (root p) (version (extend (generation c) p (PIdx 0))) (path p ++ [PIdx i])) (seq 0 (List.length vs))
               = elements_at p (generation c) PIdx (List.length vs)).
  { unfold elements_at, extend. cbn [version is_dynamic]. destruct (version p); reflexivity. }
  rewrite Eq. apply (wp_for_each I); [exact H0 | |].
  - intros i q u Hq Hi. destruct (element_place M p PIdx (VVec t vs) (List.length vs) vs F) with (c := c) (i := i) (q := q)
      as [w [W [Fw R]]]; auto. eapply Hbody; eauto.
  - intros u Hu. apply Hend. unfold elements_at in Hu. rewrite length_map, length_seq in Hu. exact Hu.
Qed.
Lemma wp_each_row : forall (I : nat -> state -> Prop) M p o k w rows body Q E s,
  fetch M p = Some (VMap o k w rows) -> extends M (memory s) -> I 0 s ->
  (forall i r q s, nth_error rows i = Some r -> fetch M q = Some (VPair (fst r) (snd r)) -> root q = root p -> I i s ->
     wp (body q) (fun u (c : control) => match c with
       | CBreak => Q u CNext | CReturn r => Q u (CReturn r) | CNext | CContinue => I (S i) u end) E s) ->
  (forall s, I (List.length rows) s -> Q s CNext) ->
  wp (ps <- elements (RLoc p) ; for_each ps body) Q E s.
Proof.
  intros I M p o k w rows body Q E s F X H0 Hbody Hend. apply wp_chain. unfold elements.
  apply wp_chain. eapply wp_load; [eapply fetch_extends; eauto | reflexivity |].
  assert (L : exists c, lookup (root p) M = Some c /\ current p c = true).
  { unfold fetch in F. destruct (lookup (root p) M) as [c|]; [|discriminate]. exists c. split; [reflexivity|].
    destruct (current p c); [reflexivity | discriminate]. }
  destruct L as [c [Lc Cc]].
  apply wp_chain. eapply wp_part_at; [exact (X _ _ Lc) | exact Cc |]. apply wp_ret.
  assert (Eq : map (fun i => Place (root p) (version (extend (generation c) p (PIdx 0))) (path p ++ [PRow i])) (seq 0 (List.length rows))
               = elements_at p (generation c) PRow (List.length rows)).
  { unfold elements_at, extend. cbn [version is_dynamic]. destruct (version p); reflexivity. }
  rewrite Eq. apply (wp_for_each I); [exact H0 | |].
  - intros i q u Hq Hi.
    destruct (element_place M p PRow (VMap o k w rows) (List.length rows) (map (fun r => VPair (fst r) (snd r)) rows) F)
      with (c := c) (i := i) (q := q) as [x [W [Fw R]]]; auto.
    + apply length_map.
    + intros j x Hx. cbn [step_get]. rewrite nth_error_map in Hx. exact Hx.
    + rewrite nth_error_map in W. destruct (nth_error rows i) as [r|] eqn:Er; [|discriminate]. injection W as <-.
      eapply Hbody; eauto.
  - intros u Hu. apply Hend. unfold elements_at in Hu. rewrite length_map, length_seq in Hu. exact Hu.
Qed.

(* Iterators: the place of the container as it is now. *)
Lemma wp_anchor_at : forall p c (Q : state -> place -> Prop) E s,
  lookup (root p) (memory s) = Some c -> current p c = true ->
  Q s (Place (root p) (Some match version p with Some g => g | None => generation c end) (path p)) -> wp (anchor p) Q E s.
Proof.
  intros p c Q E s L C H. apply (wp_now _ _ s (Place (root p) (Some match version p with Some g => g | None => generation c end) (path p))); [|exact H].
  intros d. unfold anchor. rewrite L, C. reflexivity.
Qed.
Lemma wp_anchor : forall M p v (Q : state -> place -> Prop) E s,
  fetch M p = Some v -> extends M (memory s) ->
  (forall q, fetch M q = Some v -> root q = root p -> path q = path p -> Q s q) -> wp (anchor p) Q E s.
Proof.
  intros M p v Q E s F X K. unfold fetch in F. destruct (lookup (root p) M) as [c|] eqn:L; [|discriminate].
  destruct (current p c) eqn:C; [|discriminate]. apply (wp_anchor_at p c); [exact (X _ _ L) | exact C |].
  apply K; [|reflexivity | reflexivity]. unfold fetch, current in *. cbn [root version path]. rewrite L.
  destruct (version p) as [g|]; [rewrite C; exact F | rewrite Nat.eqb_refl; exact F].
Qed.
Lemma same_place_paths : forall p q, root p = root q -> path p = path q -> same_place p q = true.
Proof.
  intros [a v x] [b w y] R P. cbn [root path] in *. subst. unfold same_place. cbn [root path]. rewrite Nat.eqb_refl. cbn [andb].
  induction y as [|[] y IH]; cbn; rewrite ?Pos.eqb_refl, ?Nat.eqb_refl; auto.
Qed.
Lemma wp_equal_iterators : forall refuse p i q j v w (Q : state -> value -> Prop) E s,
  fetch (memory s) p = Some v -> fetch (memory s) q = Some w -> root p = root q -> path p = path q ->
  Q s (VBool (Nat.eqb i j)) -> wp (binary refuse BEq (VIter p i) (VIter q j)) Q E s.
Proof.
  intros refuse p i q j v w Q E s F G R P H. cbn [binary equality]. apply wp_chain, wp_chain. eapply wp_peek; [exact F|].
  apply wp_chain. eapply wp_peek; [exact G|]. rewrite same_place_paths by assumption. returns_by H.
Qed.
Lemma wp_differ_iterators : forall refuse p i q j v w (Q : state -> value -> Prop) E s,
  fetch (memory s) p = Some v -> fetch (memory s) q = Some w -> root p = root q -> path p = path q ->
  Q s (VBool (negb (Nat.eqb i j))) -> wp (binary refuse BNe (VIter p i) (VIter q j)) Q E s.
Proof.
  intros refuse p i q j v w Q E s F G R P H. cbn [binary equality]. apply wp_chain, wp_chain. eapply wp_peek; [exact F|].
  apply wp_chain. eapply wp_peek; [exact G|]. rewrite same_place_paths by assumption. returns_by H.
Qed.
