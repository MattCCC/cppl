(* The same schedule serves the whole history, including the failing
   call on an exceptional path. Intermediate heaps remain represented
   at every successful prefix, with the old capacity after pop and clear. *)
From Stdlib Require Import List ZArith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxHeap NativeCxxHeapLogic
  NativeKernelProgram NativeKernelFrameBuffer NativeKernelFrameBufferSteps
  NativeKernelFrameBufferHistory NativeKernelFrameBufferEdits.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.

Inductive edits : list value -> nat -> list edit -> list value -> nat -> Prop :=
| done xs cap : edits xs cap [] xs cap
| step xs cap op ys size ops zs last :
    changes xs cap op ys size -> edits ys size ops zs last ->
    edits xs cap (op :: ops) zs last.

Fixpoint run_edits {A : Type} (operation : A -> exec rv) (ops : list A) : exec unit :=
  match ops with
  | [] => ret tt
  | op :: rest => chain (operation op) (fun _ => run_edits operation rest)
  end.

Lemma chronological_app : forall es fs lo mid hi,
  chronological lo mid es -> chronological mid hi fs -> chronological lo hi (es ++ fs).
Proof.
  induction es as [|[i gap] es IH]; intros fs lo mid hi A B.
  - exact (earlier _ _ _ _ B A).
  - destruct A as [L A]. split; [exact L|]. eapply IH; eauto.
Qed.

Lemma chronological_bounds : forall events lo hi,
  chronological lo hi events -> lo <= hi.
Proof.
  induction events as [|[i tag] es IH]; intros lo hi Time; [exact Time|].
  destruct Time as [L Tail]. specialize (IH _ _ Tail). lia.
Qed.

Lemma covers_app : forall es fs f m,
  covers f m (es ++ fs) -> covers f m es /\ covers f (m + length es) fs.
Proof.
  induction es as [|e es IH]; intros fs f m A.
  - rewrite Nat.add_0_r. exact (conj I A).
  - destruct A as [L A]. destruct (IH fs f (S m) A) as [B C].
    split; [split; assumption|]. cbn [length]. now rewrite Nat.add_succ_r.
Qed.

Definition completed E t a c ops zs last n V m s :=
  below (next s) (memory s) /\ exists events, chronological n (next s) events /\
    forall f, covers f m events ->
    wp (run_edits (checker_edit E f c) ops)
      (fun u _ => next u = m + length events /\ buffer_rep E t a c s u zs last)
      (fun _ _ => False) (State V m).

Definition interrupted E t a c xs cap ops n V m s e :=
  below (next s) (memory s) /\
  exists prefix op rest ys size events,
    ops = prefix ++ op :: rest /\ edits xs cap prefix ys size /\
    0 < length events /\ chronological n (next s) events /\
    forall f, covers f m events ->
    wp (run_edits (checker_edit E f c) ops) (fun _ _ => False)
      (fun u d => next u = m + length events /\ same_allocation (Some e) (Some d) /\
         buffer_rep E t a c s u ys size) (State V m).

Theorem edit_history : forall E t a c xs cap ops zs last,
  edits xs cap ops zs last -> forall M n V m,
  below n M -> buffer_rep E t a c (State M n) (State V m) xs cap ->
  wp (run_edits (source_edit E t a) ops)
    (fun s _ => completed E t a c ops zs last n V m s)
    (interrupted E t a c xs cap ops n V m) (State M n).
Proof.
  intros E t a c xs cap ops zs last Path.
  induction Path as [xs cap|xs cap op ys size ops zs last Change Path IH]; intros M n V m B Rep.
  - apply wp_ret. split; [exact B|]. exists []. split; [apply Nat.le_refl|].
    intros f _. apply wp_ret. rewrite Nat.add_0_r. auto.
  - cbn [run_edits]. apply wp_chain. eapply wp_mono;
      [exact (edit_step E t M n a V m c xs cap op ys size B Rep Change)| |].
    + intros [N p] v [_ [Below [es [W [Order [Next [_ Check]]]]]]].
      eapply wp_mono; [exact (IH N p W _ Below Next)| |].
      * intros s u [Bs [fs [Time Run]]]. split; [exact Bs|].
        exists (es ++ fs). split; [eapply chronological_app; eauto|].
        intros f Cov. destruct (covers_app _ _ _ _ Cov) as [F Tail].
        apply wp_chain. eapply wp_mono; [exact (Check f F)| |intros ? ? []].
        intros z w [-> _]. rewrite length_app, Nat.add_assoc. exact (Run f Tail).
      * intros s e [Bs [prefix [bad [rest [us [k [fs [Cut [Steps [Count [Time Run]]]]]]]]]]].
        split; [exact Bs|]. exists (op :: prefix), bad, rest, us, k, (es ++ fs).
        split; [cbn; now rewrite Cut|]. split; [eapply step; eauto|].
        split; [rewrite length_app; lia|]. split; [eapply chronological_app; eauto|].
        intros f Cov. destruct (covers_app _ _ _ _ Cov) as [F Tail].
        apply wp_chain. eapply wp_mono; [exact (Check f F)| |intros ? ? []].
        intros z w [-> _]. rewrite length_app, Nat.add_assoc. exact (Run f Tail).
    + intros [N p] e [_ [Same [events [Count [Time Check]]]]]. cbn [memory next] in Same, Time. subst N.
      pose proof (chronological_bounds _ _ _ Time) as Later.
      split; [eapply below_later; [exact B|exact Later]|].
      exists [], op, ops, xs, cap, events. split; [reflexivity|]. split; [constructor|].
      split; [exact Count|]. split; [exact Time|].
      intros f F. apply wp_chain. eapply wp_mono; [exact (Check f F)|intros ? ? []|].
      intros u d [-> D]. split; [reflexivity|]. split; [exact D|exact Rep].
Qed.

(* Supply the initial stores and instantiate the allocator witness. The
   single live slot may be copied, removed or preceded by a reservation. *)
Theorem from_singleton : forall refuse spare ops zs last,
  let cap := if spare : bool then 2 else 1 in
  let E := example_platform refuse in
  let t := RInt (KU 64) in
  let xs := [VSize 7] in
  let M := [(0, Cell 0 (frame (Some 1) 1 cap)); (1, Cell 0 (slots t xs cap))] in
  let V := [(0, Cell 0 (VVec t xs))] in
  let check events := run_edits (checker_edit E (replay 1 events) 0) ops in
  edits xs cap ops zs last ->
  wp (run_edits (source_edit E t 0) ops)
    (fun s _ => exists events, chronological 2 (next s) events /\
      wp (check events) (fun u _ => next u = 1 + length events /\ buffer_rep E t 0 0 s u zs last)
        (fun _ _ => False) (State V 1))
    (fun s e => exists prefix op rest ys size events,
      ops = prefix ++ op :: rest /\ edits xs cap prefix ys size /\
      0 < length events /\ chronological 2 (next s) events /\
      wp (check events) (fun _ _ => False)
        (fun u d => next u = 1 + length events /\ same_allocation (Some e) (Some d) /\
          buffer_rep E t 0 0 s u ys size) (State V 1)) (State M 2).
Proof.
  intros refuse spare ops zs last cap E t xs M V check Path.
  assert (B : below 2 M).
  { apply below_cons; [apply below_cons; [intros ? ? H; discriminate|lia]|lia]. }
  assert (Rep : buffer_rep E t 0 0 (State M 2) (State V 1) xs cap).
  { split; [unfold cap; destruct spare; vm_compute; discriminate|].
    split; [exists (Some 1)|now exists 0]. constructor.
    - now exists 0.
    - unfold xs, cap. destruct spare; cbn; lia.
    - unfold cap. destruct spare; vm_compute; discriminate.
    - constructor; [|constructor]. unfold settled. vm_compute. intuition discriminate.
    - split; [discriminate|now exists 0]. }
  eapply wp_mono; [exact (edit_history E t 0 0 xs cap ops zs last Path M 2 V 1 B Rep)| |].
  - intros s _ [_ [events [Time Run]]]. exists events. split; [exact Time|].
    exact (Run _ (replay_covers _ _)).
  - intros s e [_ [prefix [op [rest [ys [size [events [Cut [Steps [Count [Time Run]]]]]]]]]]].
    exists prefix, op, rest, ys, size, events. split; [exact Cut|]. split; [exact Steps|].
    split; [exact Count|]. split; [exact Time|]. exact (Run _ (replay_covers _ _)).
Qed.

(* Both a push into a full buffer and one into a free slot, followed by
   reuse of the remaining slot and then a clear. *)
Example mixed_path : forall cap, 1 <= cap <= 2 ->
  edits [VSize 7] cap [Duplicate 0; Pop; Ensure 4; Duplicate 0; Clear; Ensure 2] [] 4.
Proof.
  intros cap Bounds.
  eapply step; [eapply duplicate; [reflexivity|discriminate]|].
  eapply step; [apply pop; discriminate|].
  eapply step; [apply ensure; unfold word; lia|].
  eapply step; [eapply duplicate; [reflexivity|discriminate]|].
  eapply step; [apply clear_all|].
  eapply step; [apply ensure; unfold word; lia|].
  assert (Eq : Nat.max cap 2 = 2) by lia. cbn [length]. rewrite Eq.
  constructor.
Qed.
