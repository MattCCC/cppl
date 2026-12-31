(* Reasoning about runs of NativeUnrBufferMachine.

   `reach x R` says that the machine, started at configuration x, gets after
   finitely many steps, none of them a Fault, to a configuration y with
   R ns y, where ns is the record of the run (NativeUnrBufferMachine.note).
   The machine has a step function, so this is a statement about THE run from
   x: every run from x is a beginning of that one or goes on from it
   (`bruns_split`). Nothing is assumed to end: `reach` is proved by exhibiting
   the steps, and a loop by induction on what its text counts down.

   `bwp m h Q` is the same for a program m, whatever follows it and whatever
   frames lie below: it hands its result to what follows, or unwinds to the
   frames below with an exception, in a store and with a record that Q holds
   of. These are the contracts of NativeUnrBufferContracts.

   Then one rule for each operation of the machine, and one for each construct
   of NativeUnrBufferLibrary in the forms frame_buffer.hpp uses it. A rule's
   premises are what the construct needs in order to have a meaning; where one
   fails the machine faults, which is why no contract can be proved for a
   store that breaks them.

   Place under the M7 theorem: this is the proof method for the heap-level
   contracts; the counterpart of NativeCxxHeapLogic.wp, which speaks of the
   big-step reading of the same text and cannot be used for a host that takes
   one step at a time. The lemmas about stores (`put`, `drop`, `fetch_field`,
   `assign_slot_put`, ...) are those of NativeCxxHeapLogic. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxHeap NativeCxxHeapLogic NativeUnrTarget
  NativeUnrBufferMachine NativeUnrBufferLibrary.
From CppL Require NativeCxxUnits NativeCxxUnitRules.
Import ListNotations.
Local Open Scope list_scope.

(* How a program ends. *)
Inductive ending (A : Type) : Type := Normal (a : A) | Thrown (e : exception_kind).
Arguments Normal {A} a.
Arguments Thrown {A} e.
Definition lands {A} (k : A -> bcommand) (K : list bframe) (h : hstore) (r : ending A) : bconfig :=
  match r with Normal a => BRunning (k a) K h | Thrown e => BUnwound e K h end.

(* What an access through a spot leaves on record. *)
Definition looked (l : spot) (v : value) : list note := if is_seen l then [Looked l v] else [].
Definition peeked (l : spot) (v : value) : list note := if is_seen l then [Peeked l v] else [].
Definition wrote (b : bool) (l : spot) (v : value) : list note := if is_seen l then [Wrote b l v] else [].

Lemma written_defined : forall b l v, defined (written b l v).
Proof. intros b l v. induction l; cbn [written]; try exact I. exact IHl. Qed.

Section Logic.
Variable E : platform.
Variable enter : rty -> positive -> list hrv -> bcommand.

Definition reach (x : bconfig) (R : list note -> bconfig -> Prop) : Prop :=
  exists es ns y, bruns E enter x es ns y /\ Forall defined es /\ R ns y.
Definition bwp {A} (m : bprog A) (h : hstore) (Q : list note -> hstore -> ending A -> Prop) : Prop :=
  forall k K, reach (BRunning (m k) K h) (fun ns y => exists h' r, y = lands k K h' r /\ Q ns h' r).

Lemma reach_here : forall x (R : list note -> bconfig -> Prop), R [] x -> reach x R.
Proof. intros x R H. exists [], [], x. split; [constructor|]. split; [constructor | exact H]. Qed.
Lemma reach_step : forall x e y (R : list note -> bconfig -> Prop),
  bstep E enter x = Some (e, y) -> defined e -> reach y (fun ns => R (noted E x ++ ns)) -> reach x R.
Proof.
  intros x e y R S D (es & ns & z & Run & Def & H). exists (e :: es), (noted E x ++ ns), z.
  split; [eapply BNext; eassumption|]. split; [constructor; assumption | exact H].
Qed.
Lemma reach_then : forall x (Q R : list note -> bconfig -> Prop), reach x Q ->
  (forall ns y, Q ns y -> reach y (fun ms => R (ns ++ ms))) -> reach x R.
Proof.
  intros x Q R (es & ns & y & Run & Def & H) Next. destruct (Next ns y H) as (fs & ms & z & Run' & Def' & H').
  exists (es ++ fs), (ns ++ ms), z. split; [exact (bruns_trans E enter _ _ _ _ _ _ _ Run Run')|].
  split; [apply Forall_app; split; assumption | exact H'].
Qed.
Lemma reach_mono : forall x (Q R : list note -> bconfig -> Prop), reach x Q -> (forall ns y, Q ns y -> R ns y) -> reach x R.
Proof. intros x Q R (es & ns & y & Run & Def & H) Next. exists es, ns, y. auto. Qed.

(* A program inside a run, and a program made of a run. *)
Lemma reach_bwp : forall A (m : bprog A) h Q k K (R : list note -> bconfig -> Prop), bwp m h Q ->
  (forall ns h' r, Q ns h' r -> reach (lands k K h' r) (fun ms => R (ns ++ ms))) -> reach (BRunning (m k) K h) R.
Proof.
  intros A m h Q k K R W Next. apply (reach_then _ _ _ (W k K)). intros ns y (h' & r & -> & HQ). exact (Next ns h' r HQ).
Qed.
Lemma bwp_mono : forall A (m : bprog A) h (Q Q' : list note -> hstore -> ending A -> Prop), bwp m h Q ->
  (forall ns h' r, Q ns h' r -> Q' ns h' r) -> bwp m h Q'.
Proof.
  intros A m h Q Q' W Imp k K. apply (reach_mono _ _ _ (W k K)). intros ns y (h' & r & -> & HQ). exists h', r. auto.
Qed.
Lemma landed : forall A (k : A -> bcommand) K h r (Q : list note -> hstore -> ending A -> Prop), Q [] h r ->
  reach (lands k K h r) (fun ns y => exists h' r', y = lands k K h' r' /\ Q ns h' r').
Proof. intros. apply reach_here. exists h, r. auto. Qed.

(* ------------------------------------------------------------------------ *)
(* One rule for each operation. *)
Lemma reach_load : forall l k K h v (R : list note -> bconfig -> Prop), spot_fetch h l = Some v -> proper v = true ->
  reach (BRunning (k v) K h) (fun ns => R (looked l v ++ ns)) -> reach (BRunning (BLoad l k) K h) R.
Proof.
  intros l k K h v R F P H. eapply reach_step with (e := Action Access);
    [cbn [bstep perform]; rewrite F, P; reflexivity | exact I |]. cbn [noted]. rewrite F. exact H.
Qed.
Lemma reach_peek : forall l k K h v (R : list note -> bconfig -> Prop), spot_fetch h l = Some v ->
  reach (BRunning (k v) K h) (fun ns => R (peeked l v ++ ns)) -> reach (BRunning (BPeek l k) K h) R.
Proof.
  intros l k K h v R F H. eapply reach_step with (e := Action Access);
    [cbn [bstep perform]; rewrite F; reflexivity | exact I |]. cbn [noted]. rewrite F. exact H.
Qed.
Lemma reach_write : forall b l v k K h h' (R : list note -> bconfig -> Prop), spot_assign b h l v = Some h' ->
  reach (BRunning k K h') (fun ns => R (wrote b l v ++ ns)) -> reach (BRunning (BWrite b l v k) K h) R.
Proof.
  intros b l v k K h h' R F H. eapply reach_step with (e := written b l v);
    [cbn [bstep perform]; rewrite F; reflexivity | apply written_defined | exact H].
Qed.
Lemma reach_claim : forall t n k K h (R : list note -> bconfig -> Prop),
  (forall e, serve E (operation h) (asked h) [Slots t (object_size E t) n] = Some e ->
     reach (BUnwound e K (refused h))
       (fun ns => R (Claimed (operation h) (asked h) [Slots t (object_size E t) n] (Some e) :: ns))) ->
  (serve E (operation h) (asked h) [Slots t (object_size E t) n] = None ->
     reach (BRunning (k (VPtr (Some (slot (next (blocks h)) 0)))) K (claimed t n h))
       (fun ns => R (Claimed (operation h) (asked h) [Slots t (object_size E t) n] None :: ns))) ->
  reach (BRunning (BClaim t n k) K h) R.
Proof.
  intros t n k K h R Refused Granted. eapply reach_step; [reflexivity | exact I |]. cbn [noted app].
  destruct (serve E (operation h) (asked h) [Slots t (object_size E t) n]) as [e|] eqn:S;
    [exact (Refused e eq_refl) | exact (Granted eq_refl)].
Qed.
Lemma reach_free : forall p n k K h h' (R : list note -> bconfig -> Prop), freed p n h = Some h' ->
  reach (BRunning k K h') R -> reach (BRunning (BFree p n k) K h) R.
Proof.
  intros p n k K h h' R F H. eapply reach_step with (e := Action Release);
    [cbn [bstep perform]; rewrite F; reflexivity | exact I | exact H].
Qed.
Lemma reach_acquire : forall ds k K h (R : list note -> bconfig -> Prop),
  (forall e, serve E (next (client h)) 0 ds = Some e ->
     reach (BUnwound e K (ticked h)) (fun ns => R (Acquired (next (client h)) ds (Some e) :: ns))) ->
  (serve E (next (client h)) 0 ds = None ->
     reach (BRunning k K (ticked h)) (fun ns => R (Acquired (next (client h)) ds None :: ns))) ->
  reach (BRunning (BAcquire ds k) K h) R.
Proof.
  intros ds k K h R Refused Granted. eapply reach_step; [reflexivity | exact I |]. cbn [noted app].
  destruct (serve E (next (client h)) 0 ds) as [e|] eqn:S; [exact (Refused e eq_refl) | exact (Granted eq_refl)].
Qed.
Lemma reach_start : forall p k K h (R : list note -> bconfig -> Prop),
  reach (BRunning k K (started h)) (fun ns => R (Began p :: ns)) -> reach (BRunning (BStart p k) K h) R.
Proof. intros p k K h R H. eapply reach_step; [reflexivity | exact I | exact H]. Qed.
Lemma reach_begin : forall v k K h (R : list note -> bconfig -> Prop),
  reach (BRunning (k (at_cell (next (autos h)))) (BAutomatic (next (autos h)) :: K) (pushed v h)) R ->
  reach (BRunning (BBegin v k) K h) R.
Proof. intros v k K h R H. eapply reach_step; [reflexivity | exact I | exact H]. Qed.
Lemma reach_enter : forall f k K h (R : list note -> bconfig -> Prop),
  reach (BRunning k (f :: K) h) R -> reach (BRunning (BEnter f k) K h) R.
Proof. intros f k K h R H. eapply reach_step; [reflexivity | exact I | exact H]. Qed.
Lemma reach_leave_auto : forall a k K h h' (R : list note -> bconfig -> Prop), popped a h = Some h' ->
  reach (BRunning k K h') R -> reach (BRunning (BLeave k) (BAutomatic a :: K) h) R.
Proof.
  intros a k K h h' R P H. eapply reach_step with (e := Action Destroy);
    [cbn [bstep perform]; rewrite P; reflexivity | exact I | exact H].
Qed.
Lemma reach_leave_handler : forall f k K h (R : list note -> bconfig -> Prop),
  reach (BRunning k K h) R -> reach (BRunning (BLeave k) (BHandler f :: K) h) R.
Proof. intros f k K h R H. eapply reach_step; [reflexivity | exact I | exact H]. Qed.
Lemma reach_leave_noexcept : forall k K h (R : list note -> bconfig -> Prop),
  reach (BRunning k K h) R -> reach (BRunning (BLeave k) (BNoexcept :: K) h) R.
Proof. intros k K h R H. eapply reach_step; [reflexivity | exact I | exact H]. Qed.
Lemma reach_loop : forall turn k K h (R : list note -> bconfig -> Prop),
  reach (BRunning turn (BTurns turn k :: K) h) R -> reach (BRunning (BLoop turn k) K h) R.
Proof. intros turn k K h R H. eapply reach_step; [reflexivity | exact I | exact H]. Qed.
Lemma reach_turn_again : forall turn k K h (R : list note -> bconfig -> Prop),
  reach (BRunning turn (BTurns turn k :: K) h) R -> reach (BRunning (BTurn None) (BTurns turn k :: K) h) R.
Proof. intros turn k K h R H. eapply reach_step; [reflexivity | exact I | exact H]. Qed.
Lemma reach_turn_leave : forall c turn k K h (R : list note -> bconfig -> Prop),
  reach (BRunning (k c) K h) R -> reach (BRunning (BTurn (Some c)) (BTurns turn k :: K) h) R.
Proof. intros c turn k K h R H. eapply reach_step; [reflexivity | exact I | exact H]. Qed.
Lemma reach_call : forall t i args k K h (R : list note -> bconfig -> Prop),
  reach (BRunning (enter t i args) (BCaller k :: K) h) R -> reach (BRunning (BCall t i args k) K h) R.
Proof. intros t i args k K h R H. eapply reach_step; [reflexivity | exact I | exact H]. Qed.
Lemma reach_return : forall r k K h (R : list note -> bconfig -> Prop),
  reach (BRunning (k r) K h) R -> reach (BRunning (BReturn r) (BCaller k :: K) h) R.
Proof. intros r k K h R H. eapply reach_step; [reflexivity | exact I | exact H]. Qed.
Lemma reach_raise : forall e K h (R : list note -> bconfig -> Prop),
  reach (BUnwound e K h) R -> reach (BRunning (BRaise e) K h) R.
Proof. intros e K h R H. eapply reach_step; [reflexivity | exact I | exact H]. Qed.
Lemma reach_unwind_auto : forall e a K h h' (R : list note -> bconfig -> Prop), popped a h = Some h' ->
  reach (BUnwound e K h') R -> reach (BUnwound e (BAutomatic a :: K) h) R.
Proof.
  intros e a K h h' R P H. eapply reach_step with (e := Action Destroy);
    [cbn [bstep unwind]; rewrite P; reflexivity | exact I | exact H].
Qed.
Lemma reach_unwind_handler : forall e f c K h (R : list note -> bconfig -> Prop), f e = Some c ->
  reach (BRunning c K h) R -> reach (BUnwound e (BHandler f :: K) h) R.
Proof.
  intros e f c K h R F H. eapply reach_step;
    [cbn [bstep unwind]; rewrite F; reflexivity | destruct (storage_failure e); exact I | exact H].
Qed.
Lemma reach_unwind_turns : forall e turn k K h (R : list note -> bconfig -> Prop),
  reach (BUnwound e K h) R -> reach (BUnwound e (BTurns turn k :: K) h) R.
Proof. intros e turn k K h R H. eapply reach_step; [reflexivity | exact I | exact H]. Qed.
Lemma reach_unwind_caller : forall e k K h (R : list note -> bconfig -> Prop),
  reach (BUnwound e K h) R -> reach (BUnwound e (BCaller k :: K) h) R.
Proof. intros e k K h R H. eapply reach_step; [reflexivity | exact I | exact H]. Qed.

(* A call of a function whose program is known: it hands its result to the
   caller or unwinds through it. *)
Lemma reach_called : forall t i args (m : bprog hrv) k K h Q (R : list note -> bconfig -> Prop),
  enter t i args = m BReturn -> bwp m h Q ->
  (forall ns h' r, Q ns h' r -> reach (lands k K h' r) (fun ms => R (ns ++ ms))) ->
  reach (BRunning (BCall t i args k) K h) R.
Proof.
  intros t i args m k K h Q R Is W Next. apply reach_call. rewrite Is. apply (reach_bwp _ m h Q BReturn _ _ W).
  intros ns h' [a|e] HQ; cbn [lands].
  - apply reach_return. exact (Next ns h' (Normal a) HQ).
  - apply reach_unwind_caller. exact (Next ns h' (Thrown e) HQ).
Qed.
End Logic.

(* ------------------------------------------------------------------------ *)
(* Stores. An automatic object is found by its name, the newest first. *)
Lemma popped_top : forall C A B op q n c m,
  popped n (HStore C (State ((n, c) :: A) m) B op q) = Some (HStore C (State A m) B op q).
Proof. intros. unfold popped, release. cbn. rewrite Nat.eqb_refl. reflexivity. Qed.
Lemma fetch_auto_top : forall A n g v, fetch ((n, Cell g v) :: A) (at_cell n) = Some v.
Proof. intros. apply fetch_cell with (g := g). apply lookup_cons_eq. Qed.
Lemma fetch_auto_next : forall A n m c v, n <> m -> fetch A (at_cell n) = Some v -> fetch ((m, c) :: A) (at_cell n) = Some v.
Proof. intros A n m c v N H. unfold fetch in *. cbn [root at_cell] in *. rewrite lookup_cons_ne by exact N. exact H. Qed.
Lemma assign_auto_top : forall A n g v w, assign false ((n, Cell g v) :: A) (at_cell n) w = Some ((n, Cell g w) :: A).
Proof. intros. apply assign_cell_here. Qed.
Lemma assign_whole : forall M a g v w, lookup a M = Some (Cell g v) ->
  assign true M (at_cell a) w = Some (update a (Cell (S g) w) M).
Proof. intros M a g v w H. unfold assign. cbn. rewrite H. reflexivity. Qed.
Lemma remove_cell_top : forall a c M, remove_cell a ((a, c) :: M) = Some M.
Proof. intros. cbn. rewrite Nat.eqb_refl. reflexivity. Qed.
(* A slot of storage and a member of an object in a client cell are written. *)
Lemma slot_assigned : forall C A B m op q b g t xs i x xs',
  lookup b B = Some (Cell g (VVec t xs)) -> list_set i x xs = Some xs' ->
  spot_assign false (HStore C A (State B m) op q) (Slot (slot b i)) x
  = Some (HStore C A (State (put b (VVec t xs') B) m) op q).
Proof.
  intros C A B m op q b g t xs i x xs' Hb Put. cbn [spot_assign blocks memory next client autos operation asked].
  rewrite (assign_slot_put _ _ _ _ _ _ _ _ Hb Put). reflexivity.
Qed.
Lemma field_assigned : forall M n A B op q a g c fs f w fs',
  lookup a M = Some (Cell g (VObj c fs)) -> field_set f w fs = Some fs' ->
  spot_assign false (HStore (State M n) A B op q) (Raw (member (at_cell a) f)) w
  = Some (HStore (State (put a (VObj c fs') M) n) A B op q).
Proof.
  intros M n A B op q a g c fs f w fs' Hc Put. cbn [spot_assign blocks memory next client autos operation asked].
  rewrite (assign_field_put _ _ _ _ _ _ _ _ Hc Put). reflexivity.
Qed.
Lemma auto_assigned : forall C A n B op q j g v w,
  spot_assign false (HStore C (State ((j, Cell g v) :: A) n) B op q) (Auto (at_cell j)) w
  = Some (HStore C (State ((j, Cell g w) :: A) n) B op q).
Proof.
  intros. cbn [spot_assign blocks memory next client autos operation asked]. rewrite assign_auto_top. reflexivity.
Qed.

(* Sizes. *)
Lemma convert_size : forall n, word n -> convert (KU 64) (Z.of_nat n) = Z.of_nat n.
Proof. intros n W. unfold convert. rewrite in_kind_size by exact W. reflexivity. Qed.
Lemma proper_size : forall n, proper (VSize n) = true.
Proof. reflexivity. Qed.

(* ------------------------------------------------------------------------ *)
(* The constructs of the library that need no step: equations. *)
Section Equations.
Variable L : sym -> option (list (sym * rty * option value)).

Lemma truth_bool : forall b (k : bool -> bcommand), truth (HVal (VBool b)) k = k b.
Proof. intros [|] k; reflexivity. Qed.
Lemma into_own_int : forall c l z (k : value -> bcommand),
  into_own L (RInt c) (HVal (VInt l z)) k = k (VInt c (convert c z)).
Proof. reflexivity. Qed.
Lemma into_own_size : forall n (k : value -> bcommand), word n ->
  into_own L (RInt (KU 64)) (HVal (VSize n)) k = k (VSize n).
Proof. intros n k W. unfold VSize. rewrite into_own_int, convert_size by exact W. reflexivity. Qed.
Lemma into_own_pointer : forall p (k : value -> bcommand), into_own L RPtr (HVal (VPtr p)) k = k (VPtr p).
Proof. reflexivity. Qed.
Lemma combine_compares : forall op c x l y d b (k : value -> bcommand),
  both c l = Some d -> in_kind d x = true -> in_kind d y = true -> comparison_result op x y = Some b ->
  combine op (VInt c x) (VInt l y) k = k (VBool b).
Proof.
  intros op c x l y d b k B X Y R.
  assert (Eq : arith BEq c x l y = Some (KBool, Z.b2z (x =? y)%Z)) by (apply (arith_compares BEq c x l y d); auto).
  pose proof (arith_compares op c x l y d b B X Y R) as A.
  destruct op; cbn [comparison_result] in R; try discriminate R; unfold combine, binary, equality, integer, sequel, done;
    try (rewrite A; reflexivity); rewrite Eq; injection R as <-; destruct (x =? y)%Z; reflexivity.
Qed.
Lemma combine_exact : forall op c x l y d z (k : value -> bcommand),
  both c l = Some d -> in_kind d x = true -> in_kind d y = true -> exact_result op x y = Some z -> in_kind d z = true ->
  match op with BAdd | BSub => True | _ => False end ->
  combine op (VInt c x) (VInt l y) k = k (VInt d z).
Proof.
  intros op c x l y d z k B X Y R Z Op.
  assert (A : arith op c x l y = Some (d, z)) by (apply arith_exact; auto; intros ->; contradiction).
  destruct op; try contradiction; unfold combine, binary, integer; rewrite A; reflexivity.
Qed.
Lemma combine_null : forall (k : value -> bcommand), combine BNe (VPtr None) (VPtr None) k = k (VBool false).
Proof. reflexivity. Qed.
Lemma storage_size : forall t n (k : value -> bcommand), storage t (VSize n) k = BClaim t (Z.of_nat n) k.
Proof. reflexivity. Qed.
Lemma deallocate_size : forall p n (k : unit -> bcommand), deallocate p (VSize n) k = BFree p (Z.of_nat n) (k tt).
Proof. reflexivity. Qed.
Lemma initialize_settled : forall t x (k : value -> bcommand), settled L t x -> initialize L t x k = k x.
Proof.
  intros t x k [_ [_ H]]. destruct x; try contradiction; unfold initialize; destruct t; try (rewrite H; reflexivity).
Qed.
Lemma into_plain : forall t r, t <> RSpan -> into L t r = sequel (obtain r) (initialize L t).
Proof. intros t r H. destruct t; try reflexivity. contradiction. Qed.

(* An element made from a value that is not settled. Making it is a
   conversion alone, unless the value is a range that two iterators give or a
   braced list a vector copies its elements out of: there
   NativeCxxMachine.initialize reads the store or asks the allocator, and the
   host has no text for it. *)
Definition ranged (t : rty) (v : value) : bool :=
  match t, v with
  | RStr, VInit [VIter _ O; VIter _ _] => true
  | RVec _, VInit (_ :: _) => true
  | _, _ => false
  end.
Lemma initialize_unranged : forall t v, ranged t v = false ->
  initialize L t v = given Construct (coerce L conversion_depth t v).
Proof.
  intros t v R. unfold initialize.
  repeat first [reflexivity | discriminate R
    | match goal with |- context [match ?x with _ => _ end] => is_var x; destruct x end].
Qed.
Lemma machine_initialize_unranged : forall E t v, ranged t v = false ->
  NativeCxxMachine.initialize E L t v = of_option (coerce L conversion_depth t v).
Proof.
  intros E t v R. unfold NativeCxxMachine.initialize.
  repeat first [reflexivity | discriminate R
    | match goal with |- context [match ?x with _ => _ end] => is_var x; destruct x end].
Qed.

(* The types of which every value a conversion gives is settled: the value has
   the outermost constructor of its type, so it is neither moved from nor a
   std::unique_ptr that owns a node, and converting it again changes nothing
   (NativeCxxUnitRules.coerce_fixed). Four types are not such. An integer: an
   uninitialized one converts to itself. A std::unique_ptr: it may own a node.
   The type of any value: every value converts to itself. A std::span is no
   element. The element types of the kernel's buffers are classes. *)
Definition elemental (t : rty) : bool :=
  match t with RInt _ | RSpan | RUniq _ | RAny => false | _ => true end.
Lemma coerce_shape : forall f t v w, elemental t = true -> coerce L (S f) t v = Some w ->
  proper w = true /\ node_of w = None.
Proof.
  intros f t v w El H. destruct t; try discriminate El; destruct v; NativeCxxUnitRules.coerce_cases H.
  all: cbn [has_type] in *; try discriminate.
  all: repeat match goal with
       | Hx : match ?x with _ => _ end = true |- _ => is_var x; destruct x; cbv beta iota in Hx; try discriminate Hx
       | Hx : has_type _ ?x = true |- _ => is_var x; destruct x; cbn [has_type] in Hx; try discriminate Hx
       end.
  all: split; reflexivity.
Qed.
Lemma coerce_elemental : forall t v w, elemental t = true -> coerce L conversion_depth t v = Some w ->
  settled L t w.
Proof.
  intros t v w El H. split; [intros ->; discriminate El|]. split; [exact (coerce_shape _ t v w El H)|].
  pose proof (NativeCxxUnitRules.coerce_not_braced L _ t v w H) as Nb.
  pose proof (NativeCxxUnitRules.coerce_fixed L _ t v w H 11) as Fx.
  destruct w; try exact Fx. exfalso. exact (Nb _ eq_refl).
Qed.
(* So what a successful initialization of an element of such a type returns is
   settled, whatever it was made from: an lvalue of any stored value may be
   pushed, and the element is what the conversion gave. *)
Theorem initialize_elemental : forall E t v d s s' w, elemental t = true ->
  NativeCxxMachine.initialize E L t v d s = Some (Returned s' w) -> settled L t w.
Proof.
  intros E t v d s s' w El H. destruct (NativeCxxUnitRules.initialize_settled E L t v d s s' w H) as [_ Fx].
  exact (coerce_elemental t w w El Fx).
Qed.

(* v converts to the element w of type t, by a conversion alone. *)
Definition converted (t : rty) (v w : value) : Prop :=
  ranged t v = false /\ coerce L conversion_depth t v = Some w /\ settled L t w.
Lemma initialize_converted : forall t v w (k : value -> bcommand), converted t v w -> initialize L t v k = k w.
Proof. intros t v w k (R & C & _). rewrite (initialize_unranged t v R), C. reflexivity. Qed.
Lemma machine_initialize_converted : forall E t v w d s, converted t v w ->
  NativeCxxMachine.initialize E L t v d s = Some (Returned s w).
Proof. intros E t v w d s (R & C & _). rewrite (machine_initialize_unranged E t v R), C. reflexivity. Qed.
(* A settled value converts to itself, and for an elemental type every value
   that converts at all converts to an element. *)
Lemma converted_settled : forall t v, settled L t v -> converted t v v.
Proof.
  intros t v S. pose proof S as (_ & _ & C).
  split; [|split; [|exact S]]; destruct v; try contradiction; try exact C; destruct t; reflexivity.
Qed.
Lemma converted_elemental : forall t v w, elemental t = true -> ranged t v = false ->
  coerce L conversion_depth t v = Some w -> converted t v w.
Proof. intros t v w El R C. split; [exact R|]. split; [exact C | exact (coerce_elemental t v w El C)]. Qed.
Lemma converted_class : forall c v w, coerce L conversion_depth (RClass c) v = Some w -> converted (RClass c) v w.
Proof. intros c v w C. apply converted_elemental; [reflexivity | reflexivity | exact C]. Qed.
(* The types of which no value is a range: all but a string and a vector. *)
Definition unranged (t : rty) : bool := match t with RStr | RVec _ => false | _ => true end.
Lemma unranged_all : forall t v, unranged t = true -> ranged t v = false.
Proof. intros t v U. destruct t; try discriminate U; reflexivity. Qed.
Lemma binary_exact : forall op c x l y d z (k : value -> bcommand),
  both c l = Some d -> in_kind d x = true -> in_kind d y = true -> exact_result op x y = Some z -> in_kind d z = true ->
  match op with BAdd | BSub => True | _ => False end ->
  binary op (VInt c x) (VInt l y) k = k (VInt d z).
Proof.
  intros op c x l y d z k B X Y R Z Op.
  assert (A : arith op c x l y = Some (d, z)) by (apply arith_exact; auto; intros ->; contradiction).
  destruct op; try contradiction; unfold binary, integer; rewrite A; reflexivity.
Qed.
Lemma adapt_size : forall s s', word s' -> adapt L (VSize s) (VSize s') = Some (VSize s').
Proof. intros s s' W. unfold VSize. cbn [adapt]. rewrite convert_size by exact W. reflexivity. Qed.
Lemma into_own_any_int : forall c z (k : value -> bcommand), into_own L RAny (HVal (VInt c z)) k = k (VInt c z).
Proof. reflexivity. Qed.
Lemma limit_unsigned : forall b (k : value -> bcommand), limit_max (RInt (KU b)) k = k (VInt (KU b) (2 ^ b - 1)).
Proof. reflexivity. Qed.
Lemma limit_signed : forall b (k : value -> bcommand), limit_max (RInt (KI b)) k = k (VInt (KI b) (2 ^ (b - 1) - 1)).
Proof. reflexivity. Qed.
Lemma cmp_less_int : forall c x d y (k : value -> bcommand), cmp_less (VInt c x) (VInt d y) k = k (VBool (x <? y)%Z).
Proof. reflexivity. Qed.
Lemma cast_signed : forall c b z (k : value -> bcommand), cast (RInt c) (VInt (KI b) z) k = k (VInt c (convert c z)).
Proof. reflexivity. Qed.
Lemma copy_int : forall c z (k : value -> bcommand), copy (VInt c z) k = k (VInt c z).
Proof. reflexivity. Qed.
Lemma combine_divides : forall x y (k : value -> bcommand),
  in_kind (KU 64) x = true -> in_kind (KU 64) y = true -> y <> 0%Z ->
  combine BDiv (VInt (KU 64) x) (VInt (KU 64) y) k = k (VInt (KU 64) (x / y)).
Proof.
  intros x y k X Y N. unfold combine, binary, integer.
  rewrite (arith_divides BDiv (KU 64) x (KU 64) y 64 eq_refl X Y N I). reflexivity.
Qed.
Lemma span_null : forall (k : value -> bcommand), span_of (VPtr None) (VSize 0) k = k null_span.
Proof. reflexivity. Qed.
Lemma combine_set : forall p (k : value -> bcommand), combine BNe (VPtr (Some p)) (VPtr None) k = k (VBool true).
Proof. reflexivity. Qed.
End Equations.

(* ------------------------------------------------------------------------ *)
(* The constructs that take steps, in the forms the member functions use
   them. A store is written out where a rule changes it. *)
Section Rules.
Variable E : platform.
Variable enter : rty -> positive -> list hrv -> bcommand.
Variable L : sym -> option (list (sym * rty * option value)).
Local Abbreviation reaches := (reach E enter).

Ltac expose := cbv beta iota zeta delta [combine offset block_length pointed sequel peek load store done fault given
  element read construct_at destroy_at span_of compound assign_to store_converted obtain_own obtain copy slot
  deallocate acquire throw].

(* An object of the function from an integer or a pointer that lies somewhere. *)
Lemma reach_into_int_loc : forall c l (kont : value -> bcommand) K h d z (R : list note -> bconfig -> Prop),
  spot_fetch h l = Some (VInt d z) ->
  reaches (BRunning (kont (VInt c (convert c z))) K h) (fun ns => R (looked l (VInt d z) ++ ns)) ->
  reaches (BRunning (into_own L (RInt c) (HLoc l) kont) K h) R.
Proof. intros c l kont K h d z R Fe H. eapply reach_load; [exact Fe | reflexivity | exact H]. Qed.
Lemma reach_into_pointer_loc : forall l (kont : value -> bcommand) K h p (R : list note -> bconfig -> Prop),
  spot_fetch h l = Some (VPtr p) ->
  reaches (BRunning (kont (VPtr p)) K h) (fun ns => R (looked l (VPtr p) ++ ns)) ->
  reaches (BRunning (into_own L RPtr (HLoc l) kont) K h) R.
Proof. intros l kont K h p R Fe H. eapply reach_load; [exact Fe | reflexivity | exact H]. Qed.

(* p + z, with a look at the storage p points into. *)
Lemma reach_offset : forall b i c z (kont : value -> bcommand) K h t xs (R : list note -> bconfig -> Prop),
  spot_fetch h (Slot (at_cell b)) = Some (VVec t xs) -> (0 <= Z.of_nat i + z <= Z.of_nat (List.length xs))%Z ->
  reaches (BRunning (kont (VPtr (Some (slot b (Z.to_nat (Z.of_nat i + z)))))) K h) R ->
  reaches (BRunning (combine BAdd (VPtr (Some (slot b i))) (VInt c z) kont) K h) R.
Proof.
  intros b i c z kont K h t xs R Fe In H. expose. eapply reach_peek; [exact Fe|]. cbn [peeked is_seen app]. cbv beta iota.
  replace ((0 <=? Z.of_nat i + z)%Z && (Z.of_nat i + z <=? Z.of_nat (List.length xs))%Z) with true
    by (symmetry; apply andb_true_intro; split; apply Z.leb_le; lia).
  exact H.
Qed.

(* p[i] for the pointer and the index two objects hold. *)
Lemma reach_element : forall ld li (kont : hrv -> bcommand) K h b i t xs (R : list note -> bconfig -> Prop),
  spot_fetch h ld = Some (VPtr (Some (slot b 0))) -> spot_fetch h li = Some (VSize i) ->
  spot_fetch h (Slot (at_cell b)) = Some (VVec t xs) -> i < List.length xs ->
  is_seen ld = false -> is_seen li = false ->
  reaches (BRunning (kont (HLoc (Slot (slot b i)))) K h) R ->
  reaches (BRunning (element (HLoc ld) (HLoc li) kont) K h) R.
Proof.
  intros ld li kont K h b i t xs R Fd Fi Fb Lt Sd Si H. expose.
  eapply reach_load; [exact Fd | reflexivity |]. unfold looked. rewrite Sd. cbn [app]. cbv beta iota.
  eapply reach_load; [exact Fi | reflexivity |]. unfold looked. rewrite Si. cbn [app]. cbv beta iota.
  rewrite index_size. cbv beta iota.
  eapply reach_peek; [exact Fb|]. cbn [peeked is_seen app]. cbv beta iota.
  replace ((0 <=? Z.of_nat 0 + Z.of_nat i)%Z && (Z.of_nat 0 + Z.of_nat i <=? Z.of_nat (List.length xs))%Z) with true
    by (symmetry; apply andb_true_intro; split; apply Z.leb_le; lia).
  replace (Z.to_nat (Z.of_nat 0 + Z.of_nat i)) with i by lia.
  eapply reach_peek; [exact Fb|]. cbn [peeked is_seen app]. cbv beta iota.
  rewrite (proj2 (Nat.ltb_lt _ _) Lt). exact H.
Qed.

(* std::span{p, n}. *)
Lemma reach_span : forall b n (kont : value -> bcommand) K h t xs (R : list note -> bconfig -> Prop),
  spot_fetch h (Slot (at_cell b)) = Some (VVec t xs) -> n <= List.length xs ->
  reaches (BRunning (kont (VSpan (at_cell b) 0 n)) K h) R ->
  reaches (BRunning (span_of (VPtr (Some (slot b 0))) (VSize n) kont) K h) R.
Proof.
  intros b n kont K h t xs R Fb Le H. unfold VSize. expose.
  eapply reach_peek; [exact Fb|]. cbn [peeked is_seen app]. cbv beta iota.
  replace ((0 <=? Z.of_nat n)%Z && (Z.of_nat 0 + Z.of_nat n <=? Z.of_nat (List.length xs))%Z) with true
    by (symmetry; apply andb_true_intro; split; apply Z.leb_le; lia).
  rewrite Nat2Z.id. exact H.
Qed.

(* std::destroy_at(p): the slot holds an object and is vacant afterwards. *)
Lemma reach_destroy : forall b i (kont : unit -> bcommand) K C A B m op q g t xs x xs' (R : list note -> bconfig -> Prop),
  lookup b B = Some (Cell g (VVec t xs)) -> nth_error xs i = Some x -> is_vacant x = false ->
  list_set i vacant xs = Some xs' ->
  reaches (BRunning (kont tt) K (HStore C A (State (put b (VVec t xs') B) m) op q)) R ->
  reaches (BRunning (destroy_at (VPtr (Some (slot b i))) kont) K (HStore C A (State B m) op q)) R.
Proof.
  intros b i kont K C A B m op q g t xs x xs' R Hb Nth Occ Put H.
  assert (Lt : Nat.ltb i (List.length xs) = true) by (apply Nat.ltb_lt; apply nth_error_Some; congruence).
  expose.
  eapply reach_peek; [exact (fetch_cell _ _ _ _ Hb)|]. cbn [peeked is_seen app]. cbv beta iota. rewrite Lt.
  eapply reach_peek; [exact (eq_trans (fetch_slot _ _ _ _ _ i Hb) Nth)|]. cbn [peeked is_seen app]. cbv beta iota.
  rewrite Occ.
  eapply reach_write; [exact (slot_assigned _ _ _ _ _ _ _ _ _ _ _ _ _ Hb Put)|].
  exact H.
Qed.

(* std::construct_at(p, r), up to the object it makes: the storage is looked
   at, then the object is made from r, then the slot must be vacant. *)
Definition fill (b i : nat) (kont : value -> bcommand) (x : value) : bcommand :=
  BPeek (Slot (slot b i)) (fun old =>
    (if is_vacant old then fun k : value -> bcommand => BWrite false (Slot (slot b i)) x (k (VPtr (Some (slot b i))))
     else fun _ => BStuck Construct) kont).
Lemma construct_open : forall b i r (kont : value -> bcommand) K h t xs (R : list note -> bconfig -> Prop),
  spot_fetch h (Slot (at_cell b)) = Some (VVec t xs) -> i < List.length xs ->
  reaches (BRunning (into L t r (fill b i kont)) K h) R ->
  reaches (BRunning (construct_at L (VPtr (Some (slot b i))) r kont) K h) R.
Proof.
  intros b i r kont K h t xs R Fb Lt H. expose.
  eapply reach_peek; [exact Fb|]. cbn [peeked is_seen app]. cbv beta iota. rewrite (proj2 (Nat.ltb_lt _ _) Lt).
  eapply reach_peek; [exact Fb|]. cbn [peeked is_seen app]. cbv beta iota. exact H.
Qed.
(* The rest of it, for the object x. *)
Lemma reach_fill : forall b i x (kont : value -> bcommand) K C A B m op q g t xs xs' (R : list note -> bconfig -> Prop),
  lookup b B = Some (Cell g (VVec t xs)) -> nth_error xs i = Some vacant -> list_set i x xs = Some xs' ->
  reaches (BRunning (kont (VPtr (Some (slot b i)))) K (HStore C A (State (put b (VVec t xs') B) m) op q)) R ->
  reaches (BRunning (fill b i kont x) K (HStore C A (State B m) op q)) R.
Proof.
  intros b i x kont K C A B m op q g t xs xs' R Hb Nth Put H. unfold fill.
  eapply reach_peek; [exact (eq_trans (fetch_slot _ _ _ _ _ i Hb) Nth)|]. cbn [peeked is_seen app is_vacant vacant].
  eapply reach_write; [exact (slot_assigned _ _ _ _ _ _ _ _ _ _ _ _ _ Hb Put)|].
  exact H.
Qed.

(* allocator_.deallocate(p, n): the whole storage, every slot vacant. *)
Lemma reach_release : forall b cap (kont : unit -> bcommand) K C A B m op q g t xs (R : list note -> bconfig -> Prop),
  lookup b B = Some (Cell g (VVec t xs)) -> List.length xs = cap -> forallb is_vacant xs = true ->
  reaches (BRunning (kont tt) K (HStore C A (State (drop b B) m) op q)) R ->
  reaches (BRunning (deallocate (VPtr (Some (slot b 0))) (VSize cap) kont) K (HStore C A (State B m) op q)) R.
Proof.
  intros b cap kont K C A B m op q g t xs R Hb Len Vac H. unfold VSize. expose.
  eapply reach_free; [|exact H]. unfold freed. cbn [blocks memory next client autos operation asked].
  rewrite Hb, Len, Z.eqb_refl, Vac, (remove_cell_drop _ _ _ Hb). reflexivity.
Qed.

(* A member of the header gets a value: x = v. *)
Lemma reach_store_field : forall a f z (kont : unit -> bcommand) K M n A B op q g c fs old w fs'
    (R : list note -> bconfig -> Prop),
  lookup a M = Some (Cell g (VObj c fs)) -> field_get f fs = Some old -> adapt L old z = Some w -> is_scalar w = true ->
  field_set f w fs = Some fs' ->
  reaches (BRunning (kont tt) K (HStore (State (put a (VObj c fs') M) n) A B op q)) R ->
  reaches (BRunning (store_converted L (Raw (member (at_cell a) f)) z kont) K (HStore (State M n) A B op q)) R.
Proof.
  intros a f z kont K M n A B op q g c fs old w fs' R Hc Get Ad Sc Put H. expose.
  eapply reach_peek; [exact (eq_trans (fetch_field _ _ _ _ _ f Hc) Get)|]. cbn [peeked is_seen app]. cbv beta iota.
  rewrite Ad. cbv beta iota. rewrite Sc. cbn [negb].
  eapply reach_write; [exact (field_assigned _ _ _ _ _ _ _ _ _ _ _ _ _ Hc Put)|].
  exact H.
Qed.
(* ++x and --x for a size member of the header. *)
Lemma reach_bump_field : forall op a f (kont : hrv -> bcommand) K M n A B opn q g c fs s s' fs'
    (R : list note -> bconfig -> Prop),
  lookup a M = Some (Cell g (VObj c fs)) -> field_get f fs = Some (VSize s) -> word s -> word s' ->
  exact_result op (Z.of_nat s) 1 = Some (Z.of_nat s') -> match op with BAdd | BSub => True | _ => False end ->
  field_set f (VSize s') fs = Some fs' ->
  reaches (BRunning (kont (HLoc (Raw (member (at_cell a) f)))) K (HStore (State (put a (VObj c fs') M) n) A B opn q)) R ->
  reaches (BRunning (compound L op (Raw (member (at_cell a) f)) (HVal (VInt (KI 32) 1)) kont) K
    (HStore (State M n) A B opn q)) R.
Proof.
  intros op a f kont K M n A B opn q g c fs s s' fs' R Hc Get Ws Ws' Ex Op Put H.
  unfold compound, read, sequel, done, load.
  eapply reach_load; [exact (eq_trans (fetch_field _ _ _ _ _ f Hc) Get) | reflexivity |]. cbn [looked is_seen app].
  unfold VSize. rewrite (binary_exact op (KU 64) _ (KI 32) 1 (KU 64) (Z.of_nat s'));
    [| reflexivity | apply in_kind_size; exact Ws | reflexivity | exact Ex | apply in_kind_size; exact Ws' | exact Op].
  eapply reach_store_field; [exact Hc | exact Get | apply adapt_size; exact Ws' | reflexivity | exact Put | exact H].
Qed.
(* The same for the newest object of the function. *)
Lemma reach_bump_auto : forall op j (kont : hrv -> bcommand) K C A n B opn q g s s' (R : list note -> bconfig -> Prop),
  word s -> word s' -> exact_result op (Z.of_nat s) 1 = Some (Z.of_nat s') ->
  match op with BAdd | BSub => True | _ => False end ->
  reaches (BRunning (kont (HLoc (Auto (at_cell j)))) K (HStore C (State ((j, Cell g (VSize s')) :: A) n) B opn q)) R ->
  reaches (BRunning (compound L op (Auto (at_cell j)) (HVal (VInt (KI 32) 1)) kont) K
    (HStore C (State ((j, Cell g (VSize s)) :: A) n) B opn q)) R.
Proof.
  intros op j kont K C A n B opn q g s s' R Ws Ws' Ex Op H.
  unfold compound, read, sequel, done, load.
  eapply reach_load; [apply fetch_auto_top | reflexivity |]. cbn [looked is_seen app].
  unfold VSize. rewrite (binary_exact op (KU 64) _ (KI 32) 1 (KU 64) (Z.of_nat s'));
    [| reflexivity | apply in_kind_size; exact Ws | reflexivity | exact Ex | apply in_kind_size; exact Ws' | exact Op].
  expose.
  eapply reach_peek; [apply fetch_auto_top|]. cbn [peeked is_seen app]. cbv beta iota.
  change (VInt (KU 64) (Z.of_nat s)) with (VSize s). change (VInt (KU 64) (Z.of_nat s')) with (VSize s').
  rewrite (adapt_size L s s' Ws'). cbv beta iota. cbn [is_scalar VSize negb].
  eapply reach_write; [apply auto_assigned|].
  exact H.
Qed.
(* x = y for a member of the header and an integer or pointer that lies somewhere. *)
Lemma reach_assign_field : forall a f la (kont : hrv -> bcommand) K M n A B op q g c fs old v w fs'
    (R : list note -> bconfig -> Prop),
  lookup a M = Some (Cell g (VObj c fs)) -> field_get f fs = Some old ->
  spot_fetch (HStore (State M n) A B op q) la = Some v -> is_seen la = false ->
  match v with VInt _ _ | VPtr _ => True | _ => False end ->
  match old with VInt _ _ | VPtr _ => True | _ => False end ->
  adapt L old v = Some w -> is_scalar w = true -> field_set f w fs = Some fs' ->
  reaches (BRunning (kont (HLoc (Raw (member (at_cell a) f)))) K (HStore (State (put a (VObj c fs') M) n) A B op q)) R ->
  reaches (BRunning (assign_to L (Raw (member (at_cell a) f)) (HLoc la) kont) K (HStore (State M n) A B op q)) R.
Proof.
  intros a f la kont K M n A B op q g c fs old v w fs' R Hc Get Fv Sl Vk Ok Ad Sc Put H.
  unfold assign_to, obtain_own, sequel, load, peek.
  eapply reach_load; [exact Fv | destruct v; try contradiction; reflexivity |]. unfold looked. rewrite Sl. cbn [app].
  assert (Cp : forall k', (if holds_unique_ptr v then fault Construct else copy v) k' = k' v)
    by (intros k'; destruct v; try contradiction; reflexivity).
  rewrite Cp.
  eapply reach_peek; [exact (eq_trans (fetch_field _ _ _ _ _ f Hc) Get)|]. cbn [peeked is_seen app].
  assert (Go : forall (A' : Type) (x y : A'), match old with VUniq _ => x | _ => y end = y)
    by (intros; destruct old; try contradiction; reflexivity).
  rewrite Go. unfold done.
  eapply reach_store_field; [exact Hc | exact Get | exact Ad | exact Sc | exact Put | exact H].
Qed.

(* An element of type t from an expression. What the argument must be for
   that to have a meaning, and what it leaves: a copy reads its source and,
   where the object owns storage, asks for it at the client's clock, and what
   the copy returns is converted to the element; a move reads its source and
   leaves it moved from; a value is taken as it is. The source of a copy need
   not be settled: it must be an object that can be read and copied, and
   convert where the copy returns. *)
Definition taking (t : rty) (r : hrv) (h : hstore) (Q : list note -> hstore -> ending value -> Prop) : Prop :=
  match r with
  | HVal v => settled L t v /\ Q [] h (Normal v)
  | HLoc l => exists v, spot_fetch h l = Some v /\ proper v = true /\ t <> RSpan /\
      match copying v with
      | CopyOk =>
          if owns_storage v then
            match serve E (next (client h)) 0 (copy_needs v) with
            | Some e => Q (looked l v ++ [Acquired (next (client h)) (copy_needs v) (Some e)]) (ticked h) (Thrown e)
            | None => exists w, converted L t v w /\
                Q (looked l v ++ [Acquired (next (client h)) (copy_needs v) None]) (ticked h) (Normal w)
            end
          else exists w, converted L t v w /\ Q (looked l v) h (Normal w)
      | CopyEmptyBox =>
          match serve E (next (client h)) 0 (copy_needs v) with
          | Some e => Q (looked l v ++ [Acquired (next (client h)) (copy_needs v) (Some e)]) (ticked h) (Thrown e)
          | None => Q (looked l v ++ [Acquired (next (client h)) (copy_needs v) None]) (ticked h)
                      (Thrown InvalidBoxFailure)
          end
      | CopyMoved => False
      end
  | HMove l => exists v h', spot_fetch h l = Some v /\ settled L t v /\
      (if is_scalar v then h' = h else spot_assign false h l (moved_from v) = Some h') /\
      Q (looked l v ++ (if is_scalar v then [] else wrote false l (moved_from v))) h' (Normal v)
  end.
Lemma bwp_into : forall t r h Q, taking t r h Q -> bwp E enter (into L t r) h Q.
Proof.
  intros t r h Q T k K. destruct r as [v|l|l].
  - destruct T as [S HQ]. rewrite into_plain by apply S. unfold sequel, obtain, done.
    rewrite initialize_settled by exact S. exact (landed E enter _ k K h (Normal v) Q HQ).
  - destruct T as (v & Fv & Pv & Ns & T). rewrite into_plain by exact Ns. unfold sequel, obtain, load.
    eapply reach_load; [exact Fv | exact Pv |]. cbv beta. unfold copy.
    destruct (copying v); [| |contradiction].
    + destruct (owns_storage v).
      * unfold sequel, acquire, done. apply reach_acquire; [intros e Sv | intros Sv]; rewrite Sv in T.
        -- apply reach_here. exists (ticked h), (Thrown e). split; [reflexivity | exact T].
        -- destruct T as (w & Cw & T). rewrite (initialize_converted L t v w _ Cw). apply reach_here.
           exists (ticked h), (Normal w). split; [reflexivity | exact T].
      * destruct T as (w & Cw & T). unfold done. rewrite (initialize_converted L t v w _ Cw). apply reach_here.
        exists h, (Normal w). split; [reflexivity | rewrite app_nil_r; exact T].
    + unfold sequel, acquire, throw. apply reach_acquire; [intros e Sv | intros Sv]; rewrite Sv in T.
      * apply reach_here. exists (ticked h), (Thrown e). split; [reflexivity | exact T].
      * apply reach_raise. apply reach_here. exists (ticked h), (Thrown InvalidBoxFailure). split; [reflexivity | exact T].
  - destruct T as (v & h' & Fv & S & Hh & HQ). rewrite into_plain by apply S. unfold sequel, obtain, load.
    eapply reach_load; [exact Fv | exact (proj1 (proj1 (proj2 S))) |]. cbv beta. destruct (is_scalar v).
    + subst h'. unfold done. rewrite initialize_settled by exact S. apply reach_here. exists h, (Normal v).
      split; [reflexivity | exact HQ].
    + unfold sequel, store, done. eapply reach_write; [exact Hh|]. rewrite initialize_settled by exact S.
      apply reach_here. exists h', (Normal v). split; [reflexivity | rewrite app_nil_r; exact HQ].
Qed.
End Rules.
