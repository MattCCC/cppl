From Stdlib Require Import List ZArith Lia.
From CppL Require Import Syntax NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames
  NativeCxxHeap NativeCxxHeapLogic NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelValues NativeKernelTrees NativeKernelInterface NativeKernelFrameBuffer
  NativeKernelFrameBufferSteps NativeKernelFrameBufferHistory NativeKernelFrameBufferIsolation
  NativeKernelFrameBufferEdits NativeKernelFrameBufferSequence NativeKernelFrameBufferShared
  NativeKernelFrameBufferContext NativeKernelFrameBufferExternal NativeKernelFrameBufferViews
  NativeKernelFactObjects.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Inductive fact_action := ReserveFacts | CopyFact (index : nat).
Definition source_action E size a :=
  match a with
  | ReserveFacts => source_reserve E propositions 0 size
  | CopyFact i => external_source E propositions 0 (proposition_at i)
  end.
Definition checker_action E size f a :=
  match a with
  | ReserveFacts => checker_reserve E f 0 size
  | CopyFact i => external_checker (scheduled E f) 0 (proposition_at i)
  end.

Inductive fact_change fs : list value -> nat -> fact_action -> list value -> nat -> Prop :=
| reserve_facts : fact_change fs [] 0 ReserveFacts [] (length fs)
| add_fact xs x : nth_error (statements fs) (length xs) = Some x ->
    fact_change fs xs (length fs) (CopyFact (length xs)) (xs ++ [x]) (length fs).

Definition action_time E size a start stop es :=
  match a with
  | ReserveFacts => chronological start stop es
  | CopyFact i => copy_schedule E propositions i size start stop es
  end.

Lemma action_bound : forall E size a n p es,
  action_time E size a n p es -> n <= p.
Proof.
  intros E size [|i] n p es.
  - intros R. eapply chronological_bounds; exact R.
  - intros (j & l & tail & -> & A & B & C & _).
    pose proof (chronological_bounds _ _ _ C). cbn [length]. lia.
Qed.

Definition done_action E fs k a ys size n V m s r :=
  r = RVal VUnit /\ exists es W, action_time E (length fs) a n (next s) es /\
  collected E fs k s (State W (m + length es)) ys size /\
  forall f, covers f m es -> wp (checker_action E (length fs) f a)
    (fun u w => u = State W (m + length es) /\ w = r) (fun _ _ => False) (State V m).

Definition failed_action E size a M n V m s e :=
  memory s = M /\ exists es, action_time E size a n (next s) es /\
  forall f, covers f m es -> wp (checker_action E size f a)
    (fun _ _ => False)
    (fun u d => u = State V (m + length es) /\ same_allocation (Some e) (Some d)) (State V m).

Lemma reserve_collection : forall E fs k M n V m, fits_evid (NELin fs k) ->
  collected E fs k (State M n) (State V m) [] 0 ->
  wp (source_action E (length fs) ReserveFacts)
    (done_action E fs k ReserveFacts [] (length fs) n V m)
    (failed_action E (length fs) ReserveFacts M n V m) (State M n).
Proof.
  intros E fs k M n V m [Len _] R. pose proof R as [B [_ [_ [_ Rep]]]].
  assert (W : word (length fs)) by (unfold fits_size, word in *; lia).
  eapply wp_mono; [exact (ensure_edit E propositions M n 0 V m 0 [] 0 _ B Rep W)| |].
  - intros s r [-> [Bound (es & U & Time & Next & [Conf Keep] & Run)]].
    split; [reflexivity|]. exists es, U. split.
    + exact Time.
    + split; [eapply next_collection; [exact R|exact Bound|exact Conf|exact Keep|exact Next]|exact Run].
  - intros s e [_ [Same (es & Count & Time & Run)]]. split; [exact Same|].
    exists es. exact (conj Time Run).
Qed.

Lemma copy_collection : forall E fs k M n V m xs x,
  fits_evid (NELin fs k) ->
  collected E fs k (State M n) (State V m) xs (length fs) ->
  nth_error (statements fs) (length xs) = Some x ->
  wp (source_action E (length fs) (CopyFact (length xs)))
    (done_action E fs k (CopyFact (length xs)) (xs ++ [x]) (length fs) n V m)
    (failed_action E (length fs) (CopyFact (length xs)) M n V m) (State M n).
Proof.
  intros E fs k M n V m xs x Fit All At. pose proof All as [B [_ [I [J R]]]].
  destruct (copyable_fact _ _ _ _ Fit At) as [Ok Good].
  assert (Len : length xs < length fs).
  { assert (L : length xs < length (statements fs)) by (apply nth_error_Some; congruence).
    unfold statements in L. now rewrite !length_map in L.
  }
  eapply wp_mono; [exact (push_recorded E M n V m (only_facts xs (length fs)) 0 0
    propositions xs (length fs) _ _ x B (singleton_buffer _ _ _ _ _ R) eq_refl
    (read_fact _ _ _ _ _ I At) (read_fact _ _ _ _ _ J At) Ok Good)| |].
  - intros s r [-> [Bound [Conf (es & W & Time & Keep & Next & Run)]]].
    split; [reflexivity|]. exists es, W. split; [exact Time|].
    split; [|exact Run].
    eapply next_collection; [exact All|exact Bound|exact Conf| |].
    + intros z Ne. apply Keep. intros [|i] b Eq; [injection Eq as <-; exact Ne|discriminate].
    + pose proof (proj1 Next 0 _ eq_refl) as New. unfold extended in New.
      rewrite Nat.max_l in New by lia. exact New.
  - intros s d [Same (es & Time & Run)]. split; [exact Same|]. exists es. auto.
Qed.

Theorem fact_step : forall E fs k M n V m xs cap a ys size,
  fits_evid (NELin fs k) -> collected E fs k (State M n) (State V m) xs cap ->
  fact_change fs xs cap a ys size ->
  wp (source_action E (length fs) a)
    (done_action E fs k a ys size n V m)
    (failed_action E (length fs) a M n V m) (State M n).
Proof.
  intros E fs k M n V m xs cap a ys size Fit All Step. destruct Step.
  - exact (reserve_collection _ _ _ _ _ _ _ Fit All).
  - eapply copy_collection; eassumption.
Qed.
