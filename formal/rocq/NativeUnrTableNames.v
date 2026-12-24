(* The names of the storage are apart, in every run of either machine.

   Purpose: `numbered h` says of a store that the cells of `blocks` have names
   that are apart and lie below the next name. Every transition of the table
   machine keeps it (numbered_step): an object that begins in storage of its
   own takes the next name, which is in use nowhere, TDrop gives one cell
   back, a write changes what a cell holds and no name, and every other
   transition leaves the storage. Client code keeps it at a comparison, where
   it changes its own part of the store only (numbered_client).

   There is one allocator: the nodes of a table and the storage of a buffer
   are cells of the same `blocks`, and a member of FrameBuffer runs between
   two members of OrderedTable. A host that runs both texts therefore needs
   the invariant of the transitions of NativeUnrBufferMachine too
   (numbered_bstep): there allocate takes the next name and deallocate gives
   one cell back.

   How a host uses it: this is the invariant of its store that gives the
   premise `NoDup (map fst B)` of NativeUnrTableGoals.remove_goal and the
   premise `below m B` of the contracts that make nodes. It begins with no
   storage (numbered_none); numbered_twp and numbered_otwp add it to the post
   of any contract of a member of the table, numbered_bwp to that of a member
   of the buffer, numbered_opens to any statement under `opens`, the parked
   ones of NativeUnrTableInsert among them; and numbered_assign is a write of
   client code through a reference to a key or a mapped value.

   Premises: none on the platform, on the bodies or on the program.

   Place under M7: rows `library-primitives`, OrderedTable and FrameBuffer. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeCxxLogic NativeCxxHeap NativeCxxHeapLogic NativeKernelOrderedTableRotate NativeKernelOrderedTableRemovePure
  NativeUnrTarget NativeUnrBufferMachine NativeUnrTableMachine NativeUnrTableLibrary NativeUnrTableLogic.
From CppL Require NativeKernelOrderedTableInsert NativeUnrBufferLibrary NativeUnrBufferLogic.
Import ListNotations.
Local Open Scope list_scope.

Definition numbered (h : hstore) : Prop :=
  NoDup (map fst (memory (blocks h))) /\ below (next (blocks h)) (memory (blocks h)).

(* ------------------------------------------------------------------------ *)
(* A name below which every name in use lies is in use nowhere. *)
Lemma named_in : forall a (M : heap), In a (map fst M) -> exists c, lookup a M = Some c.
Proof.
  intros a M. induction M as [|[b c] M IH]; intros I0; [destruct I0|]. cbn [lookup].
  destruct (Nat.eqb_spec a b) as [->|D]; [eexists; reflexivity|].
  destruct I0 as [E0|I0]; [destruct (D (eq_sym E0)) | exact (IH I0)].
Qed.
Lemma unused : forall n (M : heap), below n M -> ~ In n (map fst M).
Proof. intros n M B I0. destruct (named_in _ _ I0) as [c L]. exact (Nat.lt_irrefl _ (B _ _ L)). Qed.
Lemma names_dropped : forall a c (M : heap), In c (map fst (drop a M)) -> In c (map fst M).
Proof.
  intros a c M. induction M as [|[b d] M IH]; intros I0; [exact I0|]. cbn [drop] in I0.
  destruct (Nat.eqb a b); [right; exact I0|]. destruct I0 as [E0|I0]; [left; exact E0 | right; exact (IH I0)].
Qed.
Lemma apart_dropped : forall a (M : heap), NoDup (map fst M) -> NoDup (map fst (drop a M)).
Proof.
  intros a M. induction M as [|[b d] M IH]; intros N; [exact N|]. cbn [map fst] in N.
  apply NoDup_cons_iff in N. destruct N as [N1 N2]. cbn [drop]. destruct (Nat.eqb a b); [exact N2|].
  cbn [map fst]. constructor; [intros I0; exact (N1 (names_dropped _ _ _ I0)) | exact (IH N2)].
Qed.
Lemma remove_cell_is : forall a (M M' : heap), remove_cell a M = Some M' -> M' = drop a M.
Proof.
  intros a M. induction M as [|[b d] M IH]; intros M' R; cbn [remove_cell drop] in *; [discriminate|].
  destruct (Nat.eqb a b); [injection R as <-; reflexivity|].
  destruct (remove_cell a M) as [M1|]; [|discriminate]. injection R as <-. rewrite (IH M1 eq_refl). reflexivity.
Qed.

(* ------------------------------------------------------------------------ *)
(* What the transitions do to the store: a cell of either kind takes the next
   name, one is given back, a write leaves the names. *)
Lemma numbered_none : forall C A n op q, numbered (HStore C A (State [] n) op q).
Proof. intros. split; [constructor | intros a c L; discriminate L]. Qed.
Lemma numbered_client : forall C h, numbered h -> numbered (with_client C h).
Proof. intros C h N. exact N. Qed.
Lemma numbered_new : forall c C A B m op q op' q', numbered (HStore C A (State B m) op q) ->
  numbered (HStore C A (State ((m, c) :: B) (S m)) op' q').
Proof.
  intros c C A B m op q op' q' [N Bl]. cbn [blocks memory next] in *. split; cbn [blocks memory next map fst].
  - constructor; [exact (unused _ _ Bl) | exact N].
  - apply below_cons; [exact (below_le _ _ _ Bl (Nat.le_succ_diag_r m)) | exact (Nat.lt_succ_diag_r m)].
Qed.
Lemma numbered_placed : forall v h, numbered h -> numbered (placed v h).
Proof. intros v [C A [B m] op q] N. exact (numbered_new _ _ _ _ _ _ _ _ _ N). Qed.
Lemma numbered_claimed : forall t n h, numbered h -> numbered (claimed t n h).
Proof. intros t n [C A [B m] op q] N. exact (numbered_new _ _ _ _ _ _ _ _ _ N). Qed.
Lemma numbered_gone : forall a C A B m op q M, remove_cell a B = Some M -> numbered (HStore C A (State B m) op q) ->
  numbered (HStore C A (State M m) op q).
Proof.
  intros a C A B m op q M R [N Bl]. cbn [blocks memory next] in *. rewrite (remove_cell_is _ _ _ R).
  split; cbn [blocks memory next]; [exact (apart_dropped _ _ N) | exact (NativeKernelOrderedTableRemovePure.below_dropped _ _ _ Bl)].
Qed.
Lemma numbered_dropped : forall a h h', NativeUnrTableMachine.dropped a h = Some h' -> numbered h -> numbered h'.
Proof.
  intros a [C A [B m] op q] h' D N. unfold NativeUnrTableMachine.dropped in D.
  cbn [client autos blocks memory next operation asked] in D.
  destruct (remove_cell a B) as [M|] eqn:R; [|discriminate]. injection D as <-. exact (numbered_gone _ _ _ _ _ _ _ _ R N).
Qed.
Lemma numbered_freed : forall p n h h', freed p n h = Some h' -> numbered h -> numbered h'.
Proof.
  intros p n [C A [B m] op q] h' F N. unfold freed in F. cbn [client autos blocks memory next operation asked] in F.
  repeat match type of F with context [match ?x with _ => _ end] => destruct x eqn:?; try discriminate F end.
  injection F as <-. eapply numbered_gone; eassumption.
Qed.
Lemma numbered_popped : forall a h h', popped a h = Some h' -> numbered h -> numbered h'.
Proof. intros a h h' P N. unfold popped in P. destruct (release a (autos h)); [|discriminate]. injection P as <-. exact N. Qed.
Lemma numbered_assign : forall b l v h h', spot_assign b h l v = Some h' -> numbered h -> numbered h'.
Proof.
  intros b l v h h' As [N Bl]. induction l as [p|p|p|l IH]; cbn [spot_assign] in As.
  - destruct (assign b (memory (autos h)) p v); [|discriminate]. injection As as <-. split; assumption.
  - destruct (assign b (memory (blocks h)) p v) as [M|] eqn:Am; [|discriminate]. injection As as <-.
    pose proof (NativeKernelOrderedTableInsert.assign_spine _ _ _ _ _ Am) as S.
    split; cbn [blocks memory next]; [rewrite S; exact N | exact (NativeKernelOrderedTableInsert.below_spine_le _ _ _ _ S Bl (le_n _))].
  - destruct (assign b (memory (client h)) p v); [|discriminate]. injection As as <-. split; assumption.
  - exact (IH As).
Qed.

(* ------------------------------------------------------------------------ *)
(* The table machine. A run that ended without an outcome has no store. *)
Definition numbered_in (x : tconfig) : Prop :=
  match x with
  | TRunning _ _ h | TUnwound _ _ h | TStopped (Returned h _) | TStopped (Raised h _) => numbered h
  | TStopped _ => True
  end.

Section Table.
Variable E : platform.
Variable enter : bool -> instance -> positive -> list hrv -> tcommand.

Theorem numbered_step : forall x e y, tstep E enter x = Some (e, y) -> numbered_in x -> numbered_in y.
Proof.
  intros [c K h|a K h|o] e y H N; cbn [tstep] in H; [| |discriminate]; cbn [numbered_in] in N.
  - destruct c; cbn [tperform] in H; try discriminate;
      repeat match type of H with context [match ?x with _ => _ end] => destruct x eqn:? end;
      unfold twrong in H; injection H as <- <-;
      first [ exact I | exact N | exact (numbered_placed _ _ N) | eapply numbered_assign; eassumption
            | eapply numbered_dropped; eassumption | eapply numbered_popped; eassumption ].
  - unfold tunwind in H.
    repeat match type of H with context [match ?x with _ => _ end] => destruct x eqn:? end;
      unfold twrong in H; injection H as <- <-;
      first [ exact I | exact N | eapply numbered_popped; eassumption ].
Qed.
Theorem numbered_runs : forall x es ns y, truns E enter x es ns y -> numbered_in x -> numbered_in y.
Proof.
  intros x es ns y R. induction R as [x|x e y es ns z S _ IH]; intros N; [exact N|].
  exact (IH (numbered_step _ _ _ S N)).
Qed.
(* Every configuration the machine reaches while the order is answered from outside. *)
Theorem numbered_opens : forall T x (R : list mark -> tconfig -> Prop), opens E enter T x R -> numbered_in x ->
  opens E enter T x (fun ms y => R ms y /\ numbered_in y).
Proof.
  intros T x R H. induction H as [x R H|x e y R S D _ IH|c a b k K h R O _ IHa _ IHe|a b k K h c x y R O Fa Fb Sa Sb _ IH];
    intros N.
  - apply OHere. split; [exact H | exact N].
  - eapply OStep; [exact S | exact D | exact (IH (numbered_step _ _ _ S N))].
  - apply OAsk; [exact O | |]; intros C r; [apply IHa | apply IHe]; exact (numbered_client C h N).
  - eapply ONatural; [exact O | exact Fa | exact Fb | exact Sa | exact Sb | exact (IH N)].
Qed.

(* The contracts of the members keep it. *)
Theorem numbered_twp : forall A (m : tprog A) h (Q : list note -> hstore -> ending A -> Prop),
  twp E enter m h Q -> numbered h -> twp E enter m h (fun ns h' r => Q ns h' r /\ numbered h').
Proof.
  intros A m h Q W N k K. destruct (W k K) as (es & ns & y & Run & Def & h' & r & -> & HQ).
  exists es, ns, (lands k K h' r). split; [exact Run|]. split; [exact Def|]. exists h', r.
  split; [reflexivity|]. split; [exact HQ|].
  pose proof (numbered_runs _ _ _ _ Run N) as N'. destruct r; exact N'.
Qed.
Theorem numbered_otwp : forall T A (m : tprog A) h (Q : list mark -> hstore -> ending A -> Prop),
  otwp E enter T m h Q -> numbered h -> otwp E enter T m h (fun ms h' r => Q ms h' r /\ numbered h').
Proof.
  intros T A m h Q W N k K. eapply opens_mono; [exact (numbered_opens _ _ _ (W k K) N)|].
  intros ms y [(h' & r & -> & HQ) N']. exists h', r. split; [reflexivity|]. split; [exact HQ|]. destruct r; exact N'.
Qed.
End Table.

(* ------------------------------------------------------------------------ *)
(* The machine of FrameBuffer, over the same store. *)
Definition numbered_at (x : bconfig) : Prop :=
  match x with
  | BRunning _ _ h | BUnwound _ _ h | BStopped (Returned h _) | BStopped (Raised h _) => numbered h
  | BStopped _ => True
  end.

Section Buffer.
Variable E : platform.
Variable enter : rty -> positive -> list hrv -> bcommand.

Theorem numbered_bstep : forall x e y, bstep E enter x = Some (e, y) -> numbered_at x -> numbered_at y.
Proof.
  intros [c K h|a K h|o] e y H N; cbn [bstep] in H; [| |discriminate]; cbn [numbered_at] in N.
  - destruct c; cbn [perform] in H;
      repeat match type of H with context [match ?x with _ => _ end] => destruct x eqn:? end;
      unfold wrong in H; injection H as <- <-;
      first [ exact I | exact N | exact (numbered_claimed _ _ _ N) | eapply numbered_assign; eassumption
            | eapply numbered_freed; eassumption | eapply numbered_popped; eassumption ].
  - unfold unwind in H.
    repeat match type of H with context [match ?x with _ => _ end] => destruct x eqn:? end;
      unfold wrong in H; injection H as <- <-;
      first [ exact I | exact N | eapply numbered_popped; eassumption ].
Qed.
Theorem numbered_bruns : forall x es ns y, bruns E enter x es ns y -> numbered_at x -> numbered_at y.
Proof.
  intros x es ns y R. induction R as [x|x e y es ns z S _ IH]; intros N; [exact N|].
  exact (IH (numbered_bstep _ _ _ S N)).
Qed.
Theorem numbered_bwp : forall A (m : NativeUnrBufferLibrary.bprog A) h
    (Q : list note -> hstore -> NativeUnrBufferLogic.ending A -> Prop),
  NativeUnrBufferLogic.bwp E enter m h Q -> numbered h ->
  NativeUnrBufferLogic.bwp E enter m h (fun ns h' r => Q ns h' r /\ numbered h').
Proof.
  intros A m h Q W N k K. destruct (W k K) as (es & ns & y & Run & Def & h' & r & -> & HQ).
  exists es, ns, (NativeUnrBufferLogic.lands k K h' r). split; [exact Run|]. split; [exact Def|]. exists h', r.
  split; [reflexivity|]. split; [exact HQ|].
  pose proof (numbered_bruns _ _ _ _ Run N) as N'. destruct r; exact N'.
Qed.
End Buffer.
