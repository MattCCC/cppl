(* The request for an element's own storage uses the library policy at
   the source copy counter. This includes nested requests in program
   order and both failures of allocation and copying an empty box. *)
From Stdlib Require Import List ZArith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxHeap NativeCxxHeapLogic
  NativeKernelProgram NativeKernelFrameBuffer NativeKernelFrameBufferAppend
  NativeKernelFrameBufferGrowth NativeKernelFrameBufferSteps NativeKernelFrameBufferHistory
  NativeKernelFrameBufferAlias.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.

Lemma scheduled_copy : forall E f m j, f m = (j, None) ->
  forall ds part, serve (scheduled E f) m part ds = serve E j part ds.
Proof.
  intros E f m j F ds. induction ds as [|d ds IH]; intros part; [reflexivity|].
  assert (R : demand_of (scheduled E f) m d = demand_of E j d).
  { destruct d; unfold demand_of, capacity_for, room, text_room, array;
      cbn [object_size object_alignment max_size spare NativeCxxPlatform.grown scheduled
        row_size row_alignment shared_size shared_alignment text_limit inline_text]; rewrite ?F; reflexivity. }
  cbn [serve]. rewrite R. destruct (demand_of E j d) as [a l | |r]; [|apply IH|].
  - unfold invalid_length. cbn [buffer scheduled]. rewrite F. reflexivity.
  - cbn [refuses scheduled]. rewrite F, IH. reflexivity.
Qed.

Definition copy_events j q x : list event := List.repeat (j, None) (copy_tick (RLoc q) x).

Lemma element_events : forall E j p q x, j + copy_tick (RLoc q) x <= p ->
  chronological j p (copy_events j q x) /\
  forall f m r, covers f m (copy_events j q x) ->
    into_result (scheduled E f) m (RLoc r) x = into_result E j (RLoc q) x.
Proof.
  intros E j p q x Fit. unfold copy_events, copy_tick, into_result in *.
  destruct (copying x); [destruct (owns_storage x)| |].
  all: split; [cbn [List.repeat chronological]; lia|intros f m r Cov].
  all: try reflexivity.
  all: destruct Cov as [F _]; rewrite (scheduled_copy _ _ _ _ F); reflexivity.
Qed.

(* If reserve failed there was no construction. If it succeeded, the
   copy consumes exactly the remaining counters of this call. *)
Definition append_trace E m t n r x o count :=
  match serve E m 0 [Append t (S n)] with
  | Some d => count = 1 /\ same_allocation o (Some d)
  | None => count = S (copy_tick (RLoc r) x) /\ into_result E (S m) (RLoc r) x = o
  end.

Lemma plan_append : forall E t m n cap q x start stop o,
  n <= cap -> (Z.of_nat cap * object_size E t <= difference_max)%Z ->
  append_window E t (object_size E t) cap (S n) (RLoc q) x (S start) stop o ->
  exists events, 0 < length events /\ chronological start stop events /\
    (o = None -> (Z.of_nat (S n) * object_size E t <= difference_max)%Z) /\
    forall f r, covers f m events -> append_trace (scheduled E f) m t n r x o (length events).
Proof.
  intros E t m n cap q x start stop o Len Bound [j [a [L [U [Win Copy]]]]].
  assert (W : reserve_window E t (object_size E t) cap (S n) start j a).
  { unfold reserve_window. destruct (Z.of_nat (S n) <=? Z.of_nat cap)%Z; [exact Win|].
    eapply slots_enclosed; [exact Win|lia|lia]. }
  destruct (reserve_matches_indexed E t m _ _ _ _ start j Len Bound L W) as [i [I A]].
  specialize (A 0).
  destruct a as [e|].
  - subst o. exists [(i, Some (cap - n))]. split; [cbn; lia|].
    split; [cbn [chronological]; lia|]. split; [discriminate|].
    intros f r [F _]. unfold append_trace. rewrite <- reserve_append.
    rewrite (scheduled_request _ _ _ _ _ _ _ _ F).
    destruct (serve _ _ _ _) as [d|]; [exact (conj eq_refl A)|].
    destruct A as [A|[[? [? [_ A]]]|[? [? [_ A]]]]]; discriminate.
  - destruct A as [A|[[? [? [Bad _]]]|[? [? [Bad _]]]]]; [|discriminate|discriminate].
    destruct Copy as [Fit Result].
    destruct (element_events E j stop q x Fit) as [Time Run].
    exists ((i, Some (cap - n)) :: copy_events j q x). split; [cbn; lia|].
    split; [split; [lia|eapply earlier; [exact Time|lia]]|]. split.
    + intros _. exact (Forall_inv (serve_held _ _ _ _ (eq_sym A))).
    + intros f r [F Tail]. unfold append_trace. rewrite <- reserve_append.
      rewrite (scheduled_request _ _ _ _ _ _ _ _ F), <- A.
      split; [unfold copy_events; cbn [length]; rewrite repeat_length; reflexivity|].
      rewrite (Run _ _ _ Tail). exact Result.
Qed.

#[local] Arguments chain : simpl never.
#[local] Arguments ret : simpl never.
#[local] Arguments then_ : simpl never.
#[local] Arguments load : simpl never.
#[local] Arguments store : simpl never.
#[local] Arguments acquire : simpl never.
#[local] Arguments into : simpl never.

Lemma traced_copy : forall E V m c g t xs k x o count,
  lookup c V = Some (Cell g (VVec t xs)) -> nth_error xs k = Some x ->
  copying x <> CopyMoved -> settled kernel_layout t x ->
  append_trace E m t (length xs) (element c g k) x o count ->
  wp (vector_copy E c k)
    (fun u w => o = None /\
       u = State (update c (Cell (S g) (VVec t (xs ++ [x]))) V) (m + count) /\ w = RVal VUnit)
    (fun u d => u = State V (m + count) /\ same_allocation o (Some d)) (State V m).
Proof.
  intros E V m c g t xs k x o count L At Ready Sx Trace.
  destruct (vector_index _ m _ _ _ _ _ _ L At) as [G Index].
  assert (T : taken (RLoc (element c g k)) x V V) by (exact (conj G (conj Ready eq_refl))).
  unfold append_trace in Trace. unfold vector_copy. apply wp_chain.
  eapply wp_mono; [exact Index| |intros ? ? []]. intros z r [-> ->].
  unfold call_method. cbn. unfold append. go. apply wp_acquire_exact.
  - intros A. rewrite A in Trace. destruct Trace as [-> <-]. go.
    eapply wp_into_indexed; [exact T|exact Sx|intros l Eq R|intros l e Eq _ R].
    + go. eapply wp_store; [eapply assign_cell_bump; exact L|]. go.
      split; [exact R|]. split; [rewrite Nat.add_succ_r, Eq; reflexivity|reflexivity].
    + split; [rewrite Nat.add_succ_r, Eq; reflexivity|left; exact R].
  - intros e A. rewrite A in Trace. destruct Trace as [-> R]. split; [rewrite Nat.add_1_r; reflexivity|exact R].
Qed.
