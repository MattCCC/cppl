(* The counters of the heap and checker differ. For a sequence of
   FrameBuffer::reserve calls retain the source counter of each request
   and the spare capacity of its receiver. Each counter belongs to its
   own call, including calls which stop the sequence with an exception. *)
From Stdlib Require Import List ZArith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxHeapLogic NativeKernelProgram
  NativeKernelFrameBuffer NativeKernelFrameBufferGrowth NativeKernelFrameBufferSteps
  NativeKernelOrderedTableRotate NativeKernelOrderedTableRemovePure.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope exec_scope.

(* Some gap is a buffer request with that many spare slots. None
   selects the source platform's policy for an element's own copy. *)
Definition event := (nat * option nat)%type.
Definition schedule := nat -> event.

(* Operations which do not ask for storage leave their allocator entry
   unread. All other calls use the source allocator at their own index. *)
Definition scheduled (E : platform) (f : schedule) : platform :=
  {| object_size := object_size E; object_alignment := object_alignment E;
     row_size := row_size E; row_alignment := row_alignment E;
     shared_size := shared_size E; shared_alignment := shared_alignment E;
     max_size := max_size E; text_limit := text_limit E; inline_text := inline_text E;
     spare := fun op => match snd (f op) with
       | Some gap => Z.of_nat gap | None => spare E (fst (f op)) end;
     NativeCxxPlatform.grown := fun op z => match snd (f op) with
       | Some _ => z | None => NativeCxxPlatform.grown E (fst (f op)) z end;
     buffer := fun op => match snd (f op) with
       | Some _ => true | None => buffer E (fst (f op)) end;
     refuses := fun op => refuses E (fst (f op)); turn := turn E;
     object_positive := object_positive E; object_aligned := object_aligned E;
     object_multiple := object_multiple E; object_bounded := object_bounded E;
     row_positive := row_positive E; row_aligned := row_aligned E; row_holds := row_holds E;
     shared_positive := shared_positive E; shared_aligned := shared_aligned E;
     max_size_bytes := max_size_bytes E; max_size_distance := max_size_distance E;
     max_size_largest := max_size_largest E; text_limit_bytes := text_limit_bytes E;
     inline_text_fits := inline_text_fits E;
     spare_natural := fun op => ltac:(cbv beta; destruct (snd (f op)); [apply Nat2Z.is_nonneg|apply spare_natural]) |}.

Fixpoint covers (f : schedule) (m : nat) (events : list event) : Prop :=
  match events with
  | [] => True
  | e :: es => f m = e /\ covers f (S m) es
  end.

Definition replay (m : nat) (events : list event) : schedule :=
  fun op => nth (op - m) events (0, None).

Lemma replay_covers : forall m events, covers (replay m events) m events.
Proof.
  intros m events. assert (C : forall offset rest, (forall j, replay m events (offset + j) = nth j rest (0, None)) ->
     covers (replay m events) offset rest).
  { intros offset rest. revert offset. induction rest as [|e es IH]; intros offset H; [exact I|].
    split.
    - specialize (H 0). now rewrite Nat.add_0_r in H.
    - apply IH. intros j. rewrite Nat.add_succ_l, <- Nat.add_succ_r. apply (H (S j)). }
  apply C. intros j. unfold replay. now rewrite Nat.add_comm, Nat.add_sub.
Qed.

Fixpoint chronological (lo hi : nat) (events : list event) : Prop :=
  match events with
  | [] => lo <= hi
  | (i, _) :: es => lo <= i /\ chronological (S i) hi es
  end.

Lemma earlier : forall es lo hi n, chronological lo hi es -> n <= lo -> chronological n hi es.
Proof.
  intros [|[i gap] es] lo hi n; cbn; [lia|]. intros [L R] N. split; [lia|exact R].
Qed.

Lemma scheduled_request : forall E f m i t n cap k,
  f m = (i, Some (cap - n)) ->
  serve (scheduled E f) m 0 [Reserve t n (Z.of_nat k)] =
  serve (frame_view E m i 0 n cap) m 0 [Reserve t n (Z.of_nat k)].
Proof.
  intros E f m i t n cap k F.
  cbn [serve demand_of]. unfold room, capacity_for, array, invalid_length.
  cbn [object_size object_alignment max_size spare NativeCxxPlatform.grown buffer
    refuses scheduled frame_view]. rewrite F, Nat.eqb_refl. reflexivity.
Qed.

Fixpoint requests (op : nat -> exec rv) (ks : list nat) : exec unit :=
  match ks with
  | [] => ret tt
  | k :: rest => chain (op k) (fun _ => requests op rest)
  end.

Definition source_reserve E t a k :=
  frame_run E t (object_size E t) fb_reserve [RLoc (at_cell a); RVal (VSize k)].
Definition checker_reserve E f c k :=
  call_method (scheduled E f) kernel_layout MReserve (RLoc (at_cell c)) [RVal (VSize k)].

Lemma relocated_below : forall t M a data b xs k n,
  below n M -> b < n -> below n (moved_to t M a data b xs k).
Proof.
  intros t M a data b xs k n B L. unfold moved_to. apply below_app; [apply below_put|exact L].
  destruct data; [apply NativeKernelOrderedTableRemovePure.below_dropped|]; exact B.
Qed.

(* On a throw the failing call contributes an event but no capacity change. *)
Definition finished E t a c xs cap ks n m V (s : state) :=
  below (next s) (memory s) /\ exists events,
    length events = length ks /\ chronological n (next s) events /\
    forall f, covers f m events ->
    wp (requests (checker_reserve E f c) ks)
      (fun u _ => next u = m + length events /\
        buffer_rep E t a c s u xs (fold_left Nat.max ks cap))
      (fun _ _ => False) (State V m).

Definition stopped E t a c xs cap ks n m V (s : state) e :=
  below (next s) (memory s) /\ exists events,
    0 < length events <= length ks /\ chronological n (next s) events /\
    forall f, covers f m events ->
    wp (requests (checker_reserve E f c) ks)
      (fun _ _ => False)
      (fun u d => next u = m + length events /\ same_allocation (Some e) (Some d) /\
        buffer_rep E t a c s u xs (fold_left Nat.max (firstn (pred (length events)) ks) cap))
      (State V m).

Theorem reserve_history : forall E t a c xs ks cap M n V m,
  Forall word ks -> below n M ->
  buffer_rep E t a c (State M n) (State V m) xs cap ->
  wp (requests (source_reserve E t a) ks)
    (fun s _ => finished E t a c xs cap ks n m V s)
    (stopped E t a c xs cap ks n m V) (State M n).
Proof.
  intros E t a c xs ks. induction ks as [|k ks IH]; intros cap M n V m Words B Rep.
  - apply wp_ret. split; [exact B|]. exists []. split; [reflexivity|]. split; [apply Nat.le_refl|].
    intros f _. apply wp_ret. rewrite Nat.add_0_r. auto.
  - inversion_clear Words as [|? ? K Rest].
    destruct Rep as [Bound [[data H] [g L]]]. cbn [memory] in H, L.
    pose proof (holds_size _ _ _ _ _ _ _ H) as Len.
    cbn [requests]. apply wp_chain. eapply wp_mono;
      [exact (frame_reserve_indexed E t _ M n a data xs cap (RVal (VSize k)) k
        (element_width E t) H B eq_refl K)| |].
    + intros [N p] v [Win [_ [Step Change]]]. cbn [next memory] in Win, Step, Change.
      destruct (reserve_matches_indexed E t m _ _ _ _ n p Len Bound Step Win) as [i [I A]].
      specialize (A 0). destruct A as [A|[[? [? [Bad _]]]|[? [? [Bad _]]]]]; [|discriminate|discriminate].
      set (W := update c (Cell (S g) (VVec t xs)) V).
      assert (B' : below p N /\ buffer_rep E t a c (State N p) (State W (S m)) xs (Nat.max cap k)).
      { pose proof (Forall_inv (serve_held _ _ _ _ (eq_sym A))) as Fit.
        cbn [held object_size frame_view] in Fit.
        assert (Q : (Z.of_nat (Nat.max cap k) * object_size E t <= difference_max)%Z)
          by (destruct (Nat.max_spec cap k) as [[_ ->]|[_ ->]]; assumption).
        assert (U : exists h, lookup c W = Some (Cell h (VVec t xs)))
          by (exists (S g); unfold W; eapply lookup_update_same; exact L).
        destruct Change as [[Le ->] | [Lt [Mk [b [Nb ->]]]]].
        - split; [eapply below_later; [exact B|lia]|]. split; [exact Q|].
          split; [rewrite Nat.max_l by lia; now exists data|exact U].
        - split; [apply relocated_below; [eapply below_later; [exact B|lia]|lia]|].
          split; [exact Q|]. split; [|exact U]. rewrite Nat.max_r by lia.
          exists (Some b). eapply moved_to_holds;
            [exact H | exact B | lia | lia | exact Mk | exact (holds_elements _ _ _ _ _ _ _ H)]. }
      destruct B' as [B' Rep'].
      eapply wp_mono; [exact (IH _ N p W (S m) Rest B' Rep')| |].
      * intros s u [Bs [es [Size [Time Run]]]]. split; [exact Bs|].
        exists ((i, Some (cap - length xs)) :: es). split; [cbn; congruence|].
        split; [split; [lia|eapply earlier; [exact Time|lia]]|].
        intros f [F Tail]. apply wp_chain. unfold checker_reserve at 1.
        eapply reserve_method; [exact L|reflexivity|exact K|].
        rewrite (scheduled_request _ _ _ _ _ _ _ _ F), <- A.
        eapply wp_mono; [exact (Run f Tail)| |intros ? ? []].
        intros z w [T R]. split; [cbn [length]; lia|exact R].
      * intros s e [Bs [es [Size [Time Run]]]]. split; [exact Bs|].
        exists ((i, Some (cap - length xs)) :: es). split; [cbn; lia|].
        split; [split; [lia|eapply earlier; [exact Time|lia]]|].
        intros f [F Tail]. apply wp_chain. unfold checker_reserve at 1.
        eapply reserve_method; [exact L|reflexivity|exact K|].
        rewrite (scheduled_request _ _ _ _ _ _ _ _ F), <- A.
        eapply wp_mono; [exact (Run f Tail)|intros ? ? []|].
        intros z d [T [D R]]. split; [cbn [length]; lia|]. split; [exact D|].
        destruct es; [cbn in Size; lia|exact R].
    + intros [N p] e [Win [Step [Same _]]]. cbn [next memory] in Win, Step, Same. subst N.
      destruct (reserve_matches_indexed E t m _ _ _ _ n p Len Bound Step Win) as [i [I A]].
      split; [eapply below_later; [exact B|exact (Nat.lt_le_incl _ _ Step)]|].
      exists [(i, Some (cap - length xs))]. split; [cbn; lia|]. split; [cbn [chronological next]; lia|].
      intros f [F _]. apply wp_chain. unfold checker_reserve at 1.
      eapply reserve_method; [exact L|reflexivity|exact K|].
      rewrite (scheduled_request _ _ _ _ _ _ _ _ F). specialize (A 0).
      destruct (serve _ _ _ _) as [d|]; [|destruct A as [A|[[? [? [_ A]]]|[? [? [_ A]]]]]; discriminate].
      split; [cbn; lia|]. split; [exact A|].
      split; [exact Bound|]. split; [now exists data|now exists g].
Qed.

(* No initial layout, alignment of counters or allocator decisions are
   assumed for the empty buffer. Instantiate the replay schedule here. *)
Theorem reserve_from_empty : forall E t ks, Forall word ks ->
  let source := State [(0, Cell 0 (frame None 0 0))] 1 in
  let checker := State [(0, Cell 0 (VVec t []))] 1 in
  let run events := requests (checker_reserve E (replay 1 events) 0) ks in
  wp (requests (source_reserve E t 0) ks)
    (fun s _ => exists events, length events = length ks /\ chronological 1 (next s) events /\
      wp (run events)
        (fun u _ => next u = 1 + length events /\ buffer_rep E t 0 0 s u [] (fold_left Nat.max ks 0))
        (fun _ _ => False) checker)
    (fun s e => exists events, 0 < length events <= length ks /\ chronological 1 (next s) events /\
      wp (run events) (fun _ _ => False)
        (fun u d => next u = 1 + length events /\ same_allocation (Some e) (Some d) /\
          buffer_rep E t 0 0 s u [] (fold_left Nat.max (firstn (pred (length events)) ks) 0)) checker)
    source.
Proof.
  intros E t ks K source checker run.
  assert (B : below (next source) (memory source)).
  { apply below_cons; [intros ? ? H; discriminate|apply Nat.lt_0_succ]. }
  assert (R : buffer_rep E t 0 0 source checker [] 0).
  { eapply empty_buffer; reflexivity. }
  eapply wp_mono; [exact (reserve_history E t 0 0 [] ks 0 _ 1 _ 1 K B R)| |].
  all: intros s v [_ [events [Count [Order Run]]]]; exists events; split; [exact Count|];
    split; [exact Order|]; exact (Run _ (replay_covers _ _)).
Qed.
