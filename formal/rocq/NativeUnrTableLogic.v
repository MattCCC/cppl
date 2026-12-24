(* Reasoning about runs of NativeUnrTableMachine.

   `reach x R` says that the machine, started at configuration x, gets after
   finitely many steps, none of them a Fault, to a configuration y with
   R ns y, where ns is the record of the run (NativeUnrBufferMachine.note).
   The machine has a step function, so this is a statement about THE run from
   x: every run from x is a beginning of that one or goes on from it
   (`truns_split`). Nothing is assumed to end: `reach` is proved by exhibiting
   the steps, a loop by induction on the tree it walks.

   `twp m h Q` is the same for a program m, whatever follows it and whatever
   frames lie below: it hands its result to what follows, or unwinds to the
   frames below with an exception, in a store and with a record that Q holds
   of.

   `opens T x R` is the same for a member that compares keys. The machine
   does not answer `Less{}` of an order of the program: it waits at the
   question `TAsk`, and what comes after depends on the answer. So `opens`
   holds of a question when it holds of what follows EVERY answer, in a store
   of which client code may have changed its own part (`with_client`), and of
   the unwinding when the comparison throws. Its record (`mark`) has, beside
   the notes of the run, each comparison with what the two keys were and
   what was answered. Under std::less a comparison reads the two keys and its
   answer is theirs; it is recorded the same way, so one proof of a walk
   serves both orders (`opens_compare`). What `opens` means is said by two
   theorems: `opens_next` (an order of the program: the run to the next
   question, and `opens` again after every answer) and `opens_natural`
   (std::less: the run to the end, every recorded answer being that of the
   keys). `otwp` is `twp` with `opens`, and a contract proved with `twp`
   serves under it (`opens_twp`).

   Place under the M7 theorem: this is the proof method for the contracts of
   the table (NativeUnrTableRead and after); the counterpart of
   NativeCxxHeapLogic.wp, which speaks of the big-step reading of the same
   text and cannot be used for a host that takes one step at a time and stops
   where client code runs. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxHeap NativeCxxHeapLogic NativeUnrTarget
  NativeUnrBufferMachine NativeUnrTableMachine NativeUnrTableLibrary.
Import ListNotations.
Local Open Scope list_scope.

(* How a program ends. *)
Inductive ending (A : Type) : Type := Normal (a : A) | Thrown (e : exception_kind).
Arguments Normal {A} a.
Arguments Thrown {A} e.
Definition lands {A} (k : A -> tcommand) (K : list tframe) (h : hstore) (r : ending A) : tconfig :=
  match r with Normal a => TRunning (k a) K h | Thrown e => TUnwound e K h end.

(* What an access through a spot leaves on record. *)
Definition looked (l : spot) (v : value) : list note := if is_seen l then [Looked l v] else [].
Definition peeked (l : spot) (v : value) : list note := if is_seen l then [Peeked l v] else [].
Definition wrote (b : bool) (l : spot) (v : value) : list note := if is_seen l then [Wrote b l v] else [].

Lemma written_defined : forall b l v, defined (written b l v).
Proof. intros b l v. induction l; cbn [written]; try exact I. exact IHl. Qed.

(* The store with the part of client code replaced. *)
Definition with_client (C : state) (h : hstore) : hstore := HStore C (autos h) (blocks h) (operation h) (asked h).
Lemma with_client_same : forall h, with_client (client h) h = h.
Proof. intros [C A B op q]. reflexivity. Qed.

Section Logic.
Variable E : platform.
Variable enter : bool -> instance -> positive -> list hrv -> tcommand.

Definition reach (x : tconfig) (R : list note -> tconfig -> Prop) : Prop :=
  exists es ns y, truns E enter x es ns y /\ Forall defined es /\ R ns y.
Definition twp {A} (m : tprog A) (h : hstore) (Q : list note -> hstore -> ending A -> Prop) : Prop :=
  forall k K, reach (TRunning (m k) K h) (fun ns y => exists h' r, y = lands k K h' r /\ Q ns h' r).

Lemma reach_here : forall x (R : list note -> tconfig -> Prop), R [] x -> reach x R.
Proof. intros x R H. exists [], [], x. split; [constructor|]. split; [constructor | exact H]. Qed.
Lemma reach_step : forall x e y (R : list note -> tconfig -> Prop),
  tstep E enter x = Some (e, y) -> defined e -> reach y (fun ns => R (tnoted E x ++ ns)) -> reach x R.
Proof.
  intros x e y R S D (es & ns & z & Run & Def & H). exists (e :: es), (tnoted E x ++ ns), z.
  split; [eapply TNext; eassumption|]. split; [constructor; assumption | exact H].
Qed.
Lemma reach_then : forall x (Q R : list note -> tconfig -> Prop), reach x Q ->
  (forall ns y, Q ns y -> reach y (fun ms => R (ns ++ ms))) -> reach x R.
Proof.
  intros x Q R (es & ns & y & Run & Def & H) Next. destruct (Next ns y H) as (fs & ms & z & Run' & Def' & H').
  exists (es ++ fs), (ns ++ ms), z. split; [exact (truns_trans E enter _ _ _ _ _ _ _ Run Run')|].
  split; [apply Forall_app; split; assumption | exact H'].
Qed.
Lemma reach_mono : forall x (Q R : list note -> tconfig -> Prop), reach x Q -> (forall ns y, Q ns y -> R ns y) -> reach x R.
Proof. intros x Q R (es & ns & y & Run & Def & H) Next. exists es, ns, y. auto. Qed.

(* A program inside a run. *)
Lemma reach_twp : forall A (m : tprog A) h Q k K (R : list note -> tconfig -> Prop), twp m h Q ->
  (forall ns h' r, Q ns h' r -> reach (lands k K h' r) (fun ms => R (ns ++ ms))) -> reach (TRunning (m k) K h) R.
Proof.
  intros A m h Q k K R W Next. apply (reach_then _ _ _ (W k K)). intros ns y (h' & r & -> & HQ). exact (Next ns h' r HQ).
Qed.

(* ------------------------------------------------------------------------ *)
(* A rule for each operation the contracts step. *)
Lemma reach_load : forall l k K h v (R : list note -> tconfig -> Prop), spot_fetch h l = Some v -> proper v = true ->
  reach (TRunning (k v) K h) (fun ns => R (looked l v ++ ns)) -> reach (TRunning (TLoad l k) K h) R.
Proof.
  intros l k K h v R F P H. eapply reach_step with (e := Action Access);
    [cbn [tstep tperform]; rewrite F, P; reflexivity | exact I |]. cbn [tnoted]. rewrite F. exact H.
Qed.
Lemma reach_peek : forall l k K h v (R : list note -> tconfig -> Prop), spot_fetch h l = Some v ->
  reach (TRunning (k v) K h) (fun ns => R (peeked l v ++ ns)) -> reach (TRunning (TPeek l k) K h) R.
Proof.
  intros l k K h v R F H. eapply reach_step with (e := Action Access);
    [cbn [tstep tperform]; rewrite F; reflexivity | exact I |]. cbn [tnoted]. rewrite F. exact H.
Qed.
Lemma reach_write : forall b l v k K h h' (R : list note -> tconfig -> Prop), spot_assign b h l v = Some h' ->
  reach (TRunning k K h') (fun ns => R (wrote b l v ++ ns)) -> reach (TRunning (TWrite b l v k) K h) R.
Proof.
  intros b l v k K h h' R F H. eapply reach_step with (e := written b l v);
    [cbn [tstep tperform]; rewrite F; reflexivity | apply written_defined | exact H].
Qed.
Lemma reach_request_in : forall ds k K h (R : list note -> tconfig -> Prop),
  (forall e, serve E (operation h) (asked h) ds = Some e ->
     reach (TUnwound e K (more (asks E (operation h) ds) h))
       (fun ns => R (Claimed (operation h) (asked h) ds (Some e) :: ns))) ->
  (serve E (operation h) (asked h) ds = None ->
     reach (TRunning k K (more (asks E (operation h) ds) h))
       (fun ns => R (Claimed (operation h) (asked h) ds None :: ns))) ->
  reach (TRunning (TRequestIn ds k) K h) R.
Proof.
  intros ds k K h R Refused Granted. eapply reach_step; [reflexivity | exact I |]. cbn [tnoted app].
  destruct (serve E (operation h) (asked h) ds) as [e|] eqn:S; [exact (Refused e eq_refl) | exact (Granted eq_refl)].
Qed.
Lemma reach_place : forall v k K h (R : list note -> tconfig -> Prop),
  reach (TRunning (k (next (blocks h))) K (placed v h)) R -> reach (TRunning (TPlace v k) K h) R.
Proof. intros v k K h R H. eapply reach_step; [reflexivity | exact I | exact H]. Qed.
Lemma reach_drop : forall a k K h h' (R : list note -> tconfig -> Prop), dropped a h = Some h' ->
  reach (TRunning k K h') R -> reach (TRunning (TDrop a k) K h) R.
Proof.
  intros a k K h h' R F H. eapply reach_step with (e := Action Release);
    [cbn [tstep tperform]; rewrite F; reflexivity | exact I | exact H].
Qed.
(* The end of what a value owns: nothing for a null owner or a value that
   holds none, the members and the cell for the owner of a node. *)
Lemma reach_delete_null : forall k K h (R : list note -> tconfig -> Prop),
  reach (TRunning k K h) R -> reach (TRunning (TDelete (VUniq None) k) K h) R.
Proof. intros k K h R H. eapply reach_step; [reflexivity | exact I | exact H]. Qed.
Lemma reach_delete_node : forall a g c fs k K h (R : list note -> tconfig -> Prop),
  lookup a (memory (blocks h)) = Some (Cell g (VObj c fs)) ->
  reach (TRunning (delete_all (parts fs) (TDrop a k)) K h) R -> reach (TRunning (TDelete (owner a) k) K h) R.
Proof.
  intros a g c fs k K h R L H. eapply reach_step with (e := Action Destroy);
    [cbn [tstep tperform owner at_cell]; rewrite L; reflexivity | exact I | exact H].
Qed.
Lemma reach_delete_object : forall c fs k K h (R : list note -> tconfig -> Prop),
  reach (TRunning (delete_all (parts fs) k) K h) R -> reach (TRunning (TDelete (VObj c fs) k) K h) R.
Proof. intros c fs k K h R H. eapply reach_step; [reflexivity | exact I | exact H]. Qed.
Lemma reach_delete_pointer : forall p k K h (R : list note -> tconfig -> Prop),
  reach (TRunning k K h) R -> reach (TRunning (TDelete (VPtr p) k) K h) R.
Proof. intros p k K h R H. eapply reach_step; [reflexivity | exact I | exact H]. Qed.
Lemma reach_delete_int : forall c z k K h (R : list note -> tconfig -> Prop),
  reach (TRunning k K h) R -> reach (TRunning (TDelete (VInt c z) k) K h) R.
Proof. intros c z k K h R H. eapply reach_step; [reflexivity | exact I | exact H]. Qed.
Lemma reach_begin : forall v k K h (R : list note -> tconfig -> Prop),
  reach (TRunning (k (at_cell (next (autos h)))) (TAutomatic (next (autos h)) :: K) (pushed v h)) R ->
  reach (TRunning (TBegin v k) K h) R.
Proof. intros v k K h R H. eapply reach_step; [reflexivity | exact I | exact H]. Qed.
Lemma reach_enter : forall f k K h (R : list note -> tconfig -> Prop),
  reach (TRunning k (f :: K) h) R -> reach (TRunning (TEnter f k) K h) R.
Proof. intros f k K h R H. eapply reach_step; [reflexivity | exact I | exact H]. Qed.
Lemma reach_leave_auto : forall a k K h h' (R : list note -> tconfig -> Prop), popped a h = Some h' ->
  reach (TRunning k K h') R -> reach (TRunning (TLeave k) (TAutomatic a :: K) h) R.
Proof.
  intros a k K h h' R P H. eapply reach_step with (e := Action Destroy);
    [cbn [tstep tperform]; rewrite P; reflexivity | exact I | exact H].
Qed.
Lemma reach_leave_noexcept : forall k K h (R : list note -> tconfig -> Prop),
  reach (TRunning k K h) R -> reach (TRunning (TLeave k) (TNoexcept :: K) h) R.
Proof. intros k K h R H. eapply reach_step; [reflexivity | exact I | exact H]. Qed.
Lemma reach_leave_cleanup : forall c k K h (R : list note -> tconfig -> Prop),
  reach (TRunning k K h) R -> reach (TRunning (TLeave k) (TCleanup c :: K) h) R.
Proof. intros c k K h R H. eapply reach_step; [reflexivity | exact I | exact H]. Qed.
Lemma reach_loop : forall turn k K h (R : list note -> tconfig -> Prop),
  reach (TRunning turn (TTurns turn k :: K) h) R -> reach (TRunning (TLoop turn k) K h) R.
Proof. intros turn k K h R H. eapply reach_step; [reflexivity | exact I | exact H]. Qed.
Lemma reach_turn_again : forall turn k K h (R : list note -> tconfig -> Prop),
  reach (TRunning turn (TTurns turn k :: K) h) R -> reach (TRunning (TTurn None) (TTurns turn k :: K) h) R.
Proof. intros turn k K h R H. eapply reach_step; [reflexivity | exact I | exact H]. Qed.
Lemma reach_turn_leave : forall c turn k K h (R : list note -> tconfig -> Prop),
  reach (TRunning (k c) K h) R -> reach (TRunning (TTurn (Some c)) (TTurns turn k :: K) h) R.
Proof. intros c turn k K h R H. eapply reach_step; [reflexivity | exact I | exact H]. Qed.
Lemma reach_call : forall b T i args k K h (R : list note -> tconfig -> Prop),
  reach (TRunning (enter b T i args) (TCaller k :: K) h) R -> reach (TRunning (TCall b T i args k) K h) R.
Proof. intros b T i args k K h R H. eapply reach_step; [reflexivity | exact I | exact H]. Qed.
Lemma reach_return : forall r k K h (R : list note -> tconfig -> Prop),
  reach (TRunning (k r) K h) R -> reach (TRunning (TReturn r) (TCaller k :: K) h) R.
Proof. intros r k K h R H. eapply reach_step; [reflexivity | exact I | exact H]. Qed.
Lemma reach_raise : forall e K h (R : list note -> tconfig -> Prop),
  reach (TUnwound e K h) R -> reach (TRunning (TRaise e) K h) R.
Proof. intros e K h R H. eapply reach_step; [reflexivity | exact I | exact H]. Qed.
Lemma reach_unwind_auto : forall e a K h h' (R : list note -> tconfig -> Prop), popped a h = Some h' ->
  reach (TUnwound e K h') R -> reach (TUnwound e (TAutomatic a :: K) h) R.
Proof.
  intros e a K h h' R P H. eapply reach_step with (e := Action Destroy);
    [cbn [tstep tunwind]; rewrite P; reflexivity | exact I | exact H].
Qed.
Lemma reach_unwind_turns : forall e turn k K h (R : list note -> tconfig -> Prop),
  reach (TUnwound e K h) R -> reach (TUnwound e (TTurns turn k :: K) h) R.
Proof. intros e turn k K h R H. eapply reach_step; [reflexivity | exact I | exact H]. Qed.
Lemma reach_unwind_caller : forall e k K h (R : list note -> tconfig -> Prop),
  reach (TUnwound e K h) R -> reach (TUnwound e (TCaller k :: K) h) R.
Proof. intros e k K h R H. eapply reach_step; [reflexivity | exact I | exact H]. Qed.
(* An exception passes a scope that owns: its cleanup runs, then it goes on. *)
Lemma reach_unwind_cleanup : forall e c K h (R : list note -> tconfig -> Prop),
  reach (TRunning c (TPending e :: K) h) R -> reach (TUnwound e (TCleanup c :: K) h) R.
Proof. intros e c K h R H. eapply reach_step; [reflexivity | exact I | exact H]. Qed.
Lemma reach_resume : forall e K h (R : list note -> tconfig -> Prop),
  reach (TUnwound e K h) R -> reach (TRunning TResume (TPending e :: K) h) R.
Proof. intros e K h R H. eapply reach_step; [reflexivity | exact I | exact H]. Qed.

(* A call of a function whose program is known: it hands its result to the
   caller or unwinds through it. *)
Lemma reach_called : forall b T i args (m : tprog hrv) k K h Q (R : list note -> tconfig -> Prop),
  enter b T i args = m TReturn -> twp m h Q ->
  (forall ns h' r, Q ns h' r -> reach (lands k K h' r) (fun ms => R (ns ++ ms))) ->
  reach (TRunning (TCall b T i args k) K h) R.
Proof.
  intros b T i args m k K h Q R Is W Next. apply reach_call. rewrite Is. apply (reach_twp _ m h Q TReturn _ _ W).
  intros ns h' [a|e] HQ; cbn [lands].
  - apply reach_return. exact (Next ns h' (Normal a) HQ).
  - apply reach_unwind_caller. exact (Next ns h' (Thrown e) HQ).
Qed.

(* ------------------------------------------------------------------------ *)
(* Members that compare keys. *)

(* The record of a member that compares: the notes of its run and, in their
   place, each comparison `Less{}(a, b)` with what the two spots held and the
   answer, or the exception it threw. *)
Inductive mark : Type :=
| Note (n : note)
| Asked (a b : spot) (x y : option value) (answer : bool)
| Refused (a b : spot) (e : exception_kind).
Definition noting (ns : list note) : list mark := map Note ns.
Definition notes_of (ms : list mark) : list note := flat_map (fun m => match m with Note n => [n] | _ => [] end) ms.
Lemma noting_app : forall a b, noting (a ++ b) = noting a ++ noting b.
Proof. intros. apply map_app. Qed.
Lemma notes_of_noting : forall ns, notes_of (noting ns) = ns.
Proof. induction ns as [|n ns IH]; [reflexivity|]. cbn. f_equal. exact IH. Qed.
Lemma notes_of_app : forall a b, notes_of (a ++ b) = notes_of a ++ notes_of b.
Proof. intros. apply flat_map_app. Qed.

(* An order of the program: the comparison is the question at which the
   machine waits. *)
Lemma order_asks : forall T c a b k, i_order T = Some c -> order T a b k = TAsk c a b k.
Proof. intros T c a b k H. unfold order. rewrite H. reflexivity. Qed.

Lemma ikind_eqb_refl : forall c, ikind_eqb c c = true.
Proof. intros [| |b|b|]; cbn [ikind_eqb]; try reflexivity; apply Z.eqb_refl. Qed.

(* The run from x with its comparisons answered from outside. A comparison
   under std::less (`ONatural`) is the two reads `order` makes; its mark is
   the record of what they found, not a step of its own. *)
Inductive opens (T : instance) : tconfig -> (list mark -> tconfig -> Prop) -> Prop :=
| OHere : forall x (R : list mark -> tconfig -> Prop), R [] x -> opens T x R
| OStep : forall x e y (R : list mark -> tconfig -> Prop), tstep E enter x = Some (e, y) -> defined e ->
    opens T y (fun ms => R (noting (tnoted E x) ++ ms)) -> opens T x R
| OAsk : forall c a b k K h (R : list mark -> tconfig -> Prop), i_order T = Some c ->
    (forall C answer, opens T (TRunning (k answer) K (with_client C h))
       (fun ms => R (Asked a b (spot_fetch h a) (spot_fetch h b) answer :: ms))) ->
    (forall C e, opens T (TUnwound e K (with_client C h)) (fun ms => R (Refused a b e :: ms))) ->
    opens T (TRunning (TAsk c (HLoc a) (HLoc b) k) K h) R
| ONatural : forall a b k K h c x y (R : list mark -> tconfig -> Prop), i_order T = None ->
    spot_fetch h a = Some (VInt c x) -> spot_fetch h b = Some (VInt c y) -> is_seen a = false -> is_seen b = false ->
    opens T (TRunning (k (Z.ltb x y)) K h)
      (fun ms => R (Asked a b (Some (VInt c x)) (Some (VInt c y)) (Z.ltb x y) :: ms)) ->
    opens T (TRunning (order T (HLoc a) (HLoc b) k) K h) R.
Definition otwp (T : instance) {A} (m : tprog A) (h : hstore) (Q : list mark -> hstore -> ending A -> Prop) : Prop :=
  forall k K, opens T (TRunning (m k) K h) (fun ms y => exists h' r, y = lands k K h' r /\ Q ms h' r).

Lemma opens_mono : forall T x (Q R : list mark -> tconfig -> Prop), opens T x Q -> (forall ms y, Q ms y -> R ms y) -> opens T x R.
Proof.
  intros T x Q R H. revert R. induction H as [x Q H|x e y Q S D _ IH|c a b k K h Q O _ IHa _ IHe|a b k K h c x y Q O Fa Fb Sa Sb _ IH];
    intros R Imp.
  - apply OHere. exact (Imp _ _ H).
  - eapply OStep; [exact S | exact D |]. apply IH. intros ms z. apply Imp.
  - apply OAsk; [exact O | |]; intros C r; [apply IHa | apply IHe]; intros ms z; apply Imp.
  - eapply ONatural; [exact O | exact Fa | exact Fb | exact Sa | exact Sb |]. apply IH. intros ms z. apply Imp.
Qed.
Lemma opens_then : forall T x (Q R : list mark -> tconfig -> Prop), opens T x Q ->
  (forall ms y, Q ms y -> opens T y (fun ms' => R (ms ++ ms'))) -> opens T x R.
Proof.
  intros T x Q R H. revert R. induction H as [x Q H|x e y Q S D _ IH|c a b k K h Q O _ IHa _ IHe|a b k K h c x y Q O Fa Fb Sa Sb _ IH];
    intros R Next.
  - exact (Next _ _ H).
  - eapply OStep; [exact S | exact D |]. apply IH. intros ms z HQ.
    apply (opens_mono T _ _ _ (Next _ _ HQ)). intros ms' z'. rewrite app_assoc. exact (fun H => H).
  - apply OAsk; [exact O | |]; intros C r; [apply IHa | apply IHe]; intros ms z HQ; exact (Next _ _ HQ).
  - eapply ONatural; [exact O | exact Fa | exact Fb | exact Sa | exact Sb |]. apply IH. intros ms z HQ. exact (Next _ _ HQ).
Qed.

(* What is proved of the machine's own run holds under `opens`. *)
Lemma opens_runs : forall T x es ns y, truns E enter x es ns y -> Forall defined es ->
  forall R : list mark -> tconfig -> Prop, opens T y (fun ms => R (noting ns ++ ms)) -> opens T x R.
Proof.
  intros T x es ns y Run. induction Run as [x|x e y es ns z S Run IH]; intros Def R H; [exact H|].
  inversion Def as [|e0 es0 De Des]; subst. eapply OStep; [exact S | exact De |]. apply (IH Des).
  apply (opens_mono T _ _ _ H). intros ms w. rewrite noting_app, app_assoc. exact (fun H => H).
Qed.
Lemma opens_reach : forall T x (Q : list note -> tconfig -> Prop) (R : list mark -> tconfig -> Prop), reach x Q ->
  (forall ns y, Q ns y -> opens T y (fun ms => R (noting ns ++ ms))) -> opens T x R.
Proof. intros T x Q R (es & ns & y & Run & Def & H) Next. exact (opens_runs T x es ns y Run Def R (Next ns y H)). Qed.
(* A rule of `reach` as a rule of `opens`: with a record, and without. *)
Lemma opens_onward : forall T x ns y (R : list mark -> tconfig -> Prop),
  (forall R0 : list note -> tconfig -> Prop, reach y (fun ms => R0 (ns ++ ms)) -> reach x R0) ->
  opens T y (fun ms => R (noting ns ++ ms)) -> opens T x R.
Proof.
  intros T x ns y R Rule H. apply (opens_reach T x (fun ns' y' => ns' = ns /\ y' = y)).
  - apply Rule. apply reach_here. split; [apply app_nil_r | reflexivity].
  - intros ns' y' [-> ->]. exact H.
Qed.
Lemma opens_quiet : forall T x y (R : list mark -> tconfig -> Prop),
  (forall R0 : list note -> tconfig -> Prop, reach y R0 -> reach x R0) -> opens T y R -> opens T x R.
Proof. intros T x y R Rule H. apply (opens_onward T x [] y R); [intros R0 H0; apply Rule; exact H0 | exact H]. Qed.

Lemma opens_otwp : forall T A (m : tprog A) h Q k K (R : list mark -> tconfig -> Prop), otwp T m h Q ->
  (forall ms h' r, Q ms h' r -> opens T (lands k K h' r) (fun ms' => R (ms ++ ms'))) -> opens T (TRunning (m k) K h) R.
Proof.
  intros T A m h Q k K R W Next. apply (opens_then T _ _ _ (W k K)). intros ms y (h' & r & -> & HQ). exact (Next ms h' r HQ).
Qed.
Lemma opens_twp : forall T A (m : tprog A) h Q k K (R : list mark -> tconfig -> Prop), twp m h Q ->
  (forall ns h' r, Q ns h' r -> opens T (lands k K h' r) (fun ms => R (noting ns ++ ms))) -> opens T (TRunning (m k) K h) R.
Proof.
  intros T A m h Q k K R W Next. apply (opens_reach T _ _ _ (W k K)). intros ns y (h' & r & -> & HQ). exact (Next ns h' r HQ).
Qed.
Lemma twp_otwp : forall T A (m : tprog A) h (Q : list note -> hstore -> ending A -> Prop), twp m h Q ->
  otwp T m h (fun ms h' r => exists ns, ms = noting ns /\ Q ns h' r).
Proof.
  intros T A m h Q W k K. apply (opens_twp T A m h Q k K _ W). intros ns h' r HQ. apply OHere.
  exists h', r. split; [reflexivity|]. exists ns. split; [apply app_nil_r | exact HQ].
Qed.
Lemma otwp_mono : forall T A (m : tprog A) h (Q Q' : list mark -> hstore -> ending A -> Prop), otwp T m h Q ->
  (forall ms h' r, Q ms h' r -> Q' ms h' r) -> otwp T m h Q'.
Proof.
  intros T A m h Q Q' W Imp k K. apply (opens_mono T _ _ _ (W k K)). intros ms y (h' & r & -> & HQ). exists h', r. auto.
Qed.
(* A call of a function whose program is known, as `reach_called`. *)
Lemma opens_called : forall T b T' i args (m : tprog hrv) k K h Q (R : list mark -> tconfig -> Prop),
  enter b T' i args = m TReturn -> otwp T m h Q ->
  (forall ms h' r, Q ms h' r -> opens T (lands k K h' r) (fun ms' => R (ms ++ ms'))) ->
  opens T (TRunning (TCall b T' i args k) K h) R.
Proof.
  intros T b T' i args m k K h Q R Is W Next. eapply opens_quiet; [intros R0 H0; apply reach_call; exact H0|].
  rewrite Is. apply (opens_otwp T _ m h Q TReturn _ _ W). intros ms h' [a|e] HQ; cbn [lands].
  - eapply opens_quiet; [intros R0 H0; apply reach_return; exact H0|]. exact (Next ms h' (Normal a) HQ).
  - eapply opens_quiet; [intros R0 H0; apply reach_unwind_caller; exact H0|]. exact (Next ms h' (Thrown e) HQ).
Qed.

(* A comparison, for both orders: what follows it is shown for every answer
   and every state client code may have left; under std::less the two keys
   must be seen to be integers of one kind, read where no record is kept. *)
Lemma opens_compare : forall T a b k K h (R : list mark -> tconfig -> Prop),
  (i_order T = None -> exists c x y, spot_fetch h a = Some (VInt c x) /\ spot_fetch h b = Some (VInt c y) /\
     is_seen a = false /\ is_seen b = false) ->
  (forall C answer, (i_order T = None -> C = client h) -> opens T (TRunning (k answer) K (with_client C h))
     (fun ms => R (Asked a b (spot_fetch h a) (spot_fetch h b) answer :: ms))) ->
  (forall C e, i_order T <> None -> opens T (TUnwound e K (with_client C h)) (fun ms => R (Refused a b e :: ms))) ->
  opens T (TRunning (order T (HLoc a) (HLoc b) k) K h) R.
Proof.
  intros T a b k K h R Nat Cont Esc. destruct (i_order T) as [c|] eqn:O.
  - rewrite (order_asks T c _ _ _ O). apply (OAsk T c a b k K h R O).
    + intros C answer. apply Cont. intros D. discriminate D.
    + intros C e. apply Esc. intros D. discriminate D.
  - destruct (Nat eq_refl) as (c & x & y & Fa & Fb & Sa & Sb).
    apply (ONatural T a b k K h c x y R O Fa Fb Sa Sb). specialize (Cont (client h) (Z.ltb x y) (fun _ => eq_refl)).
    rewrite with_client_same, Fa, Fb in Cont. exact Cont.
Qed.

(* What `opens` means under an order of the program: the machine runs to the
   end, or to a question from which `opens` holds again after every answer. *)
Theorem opens_next : forall T x R, opens T x R -> i_order T <> None ->
  exists es ns y, truns E enter x es ns y /\ Forall defined es /\
    (R (noting ns) y \/
     exists c a b k K h, i_order T = Some c /\ y = TRunning (TAsk c (HLoc a) (HLoc b) k) K h /\
       (forall C answer, opens T (TRunning (k answer) K (with_client C h))
          (fun ms => R (noting ns ++ Asked a b (spot_fetch h a) (spot_fetch h b) answer :: ms))) /\
       (forall C e, opens T (TUnwound e K (with_client C h)) (fun ms => R (noting ns ++ Refused a b e :: ms)))).
Proof.
  intros T x R H Program. induction H as [x R H|x e y R S D _ IH|c a b k K h R O Ha _ He _|a b k K h c x y R O Fa Fb Sa Sb _ _].
  - exists [], [], x. split; [constructor|]. split; [constructor | left; exact H].
  - destruct IH as (es & ns & z & Run & Def & [Done|(c & a & b & k & K & h & O & -> & Ans & Esc)]).
    + exists (e :: es), (tnoted E x ++ ns), z. split; [eapply TNext; eassumption|]. split; [constructor; assumption|].
      left. rewrite noting_app. exact Done.
    + exists (e :: es), (tnoted E x ++ ns), (TRunning (TAsk c (HLoc a) (HLoc b) k) K h).
      split; [eapply TNext; eassumption|]. split; [constructor; assumption|]. right. exists c, a, b, k, K, h.
      split; [exact O|]. split; [reflexivity|]. split.
      * intros C answer. apply (opens_mono T _ _ _ (Ans C answer)). intros ms w. rewrite noting_app, <- app_assoc.
        exact (fun H => H).
      * intros C r. apply (opens_mono T _ _ _ (Esc C r)). intros ms w. rewrite noting_app, <- app_assoc. exact (fun H => H).
  - exists [], [], (TRunning (TAsk c (HLoc a) (HLoc b) k) K h). split; [constructor|]. split; [constructor|]. right.
    exists c, a, b, k, K, h. split; [exact O|]. split; [reflexivity|]. split; [exact Ha | exact He].
  - contradiction.
Qed.

(* What it means under std::less: the run to the end, with every recorded
   answer that of the two integers compared. *)
Definition natural (ms : list mark) : Prop :=
  Forall (fun m => match m with
    | Note _ => True
    | Asked _ _ (Some (VInt c x)) (Some (VInt d y)) answer => c = d /\ answer = Z.ltb x y
    | _ => False
    end) ms.
Theorem opens_natural : forall T, i_order T = None -> forall x R, opens T x R ->
  reach x (fun ns y => exists ms, R ms y /\ notes_of ms = ns /\ natural ms).
Proof.
  intros T Nat x R H. induction H as [x R H|x e y R S D _ IH|c a b k K h R O _ _ _ _|a b k K h c x y R O Fa Fb Sa Sb _ IH].
  - apply reach_here. exists []. split; [exact H|]. split; [reflexivity | constructor].
  - apply (reach_step x e y _ S D). apply (reach_mono _ _ _ IH). intros ns z (ms & HR & <- & N).
    exists (noting (tnoted E x) ++ ms). split; [exact HR|]. split.
    + rewrite notes_of_app, notes_of_noting. reflexivity.
    + apply Forall_app. split; [|exact N]. unfold noting. apply Forall_map. apply Forall_forall. intros n _. exact I.
  - congruence.
  - unfold order. rewrite Nat. unfold sequel, read, load.
    apply (reach_load _ _ _ _ _ _ Fa); [reflexivity|]. apply (reach_load _ _ _ _ _ _ Fb); [reflexivity|].
    unfold natural_less. rewrite ikind_eqb_refl. unfold done, looked. rewrite Sa, Sb. cbn [app].
    apply (reach_mono _ _ _ IH). intros ns z (ms & HR & <- & N).
    exists (Asked a b (Some (VInt c x)) (Some (VInt c y)) (Z.ltb x y) :: ms). split; [exact HR|].
    split; [reflexivity|]. constructor; [split; reflexivity | exact N].
Qed.
End Logic.
