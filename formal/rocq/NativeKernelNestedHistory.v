(* Retry the captured operation at changing clocks. A successful
   intermediate call is replayed with that call's actual entry state. *)
From Stdlib Require Import List Arith Bool ZArith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxLogic
  NativeCxxRepresentation NativeKernelLinearState NativeKernelLinear NativeKernelOrderedTable
  NativeKernelOrderedTableCopy NativeKernelCallerLifetime NativeKernelMemoryEntry
  NativeKernelImageStorage NativeKernelImageNodes NativeKernelSubtractCopy
  NativeKernelSubtractAgreement NativeKernelSubtractDecision NativeKernelNodeCapacity
  NativeKernelExpressionRead NativeKernelExpressionExit NativeKernelExpressionScan
  NativeKernelScannedSubtraction NativeKernelImageExecution NativeKernelPlacedSubtract
  NativeKernelTablePairRead NativeKernelSubtractionInputs NativeKernelStackOwners
  NativeKernelStackOperands NativeKernelArgumentImage NativeKernelBorrowedWindow
  NativeKernelNestedDonor NativeKernelNestedCheck NativeKernelNestedCopy
  NativeKernelNestedReplay NativeKernelReplayHistory.
Import ListNotations.
Local Open Scope nat_scope.

Section Repeated.
Variables (E : NativeCxxPlatform.platform) (low : bool) (under : sym -> ikind) (args : list rv)
  (im : image) (p q : place) (M : heap) (n a b : nat)
  (R : list (nat * Z)) (x : Z) (l : nat * nat)
  (D : list (nat * Z)) (y : Z) (r : nat * nat) (t u : tree).

Definition observed_nested (s : state) :=
  check_nested E low under args im (memory s) (next s) p q M n a b =
    Some (((R,x),l),((D,y),r),(t,u)).

Lemma nested_clock : forall s, observed_nested s -> live s.
Proof.
  intros [V m] Check. exact (proj1 (proj1
    (check_nested_exact E low under args im V m p q M n a b R x l D y r t u) Check)).
Qed.

Theorem nested_history : forall s os last, observed_nested s ->
  attempts E (RLoc p) (RLoc q) s os last ->
  Forall (decoded_exit E R D x y) os /\ memory last = memory s /\
  advances_store s last /\ observed_nested last.
Proof.
  intros s os last Check Run. revert Check.
  induction Run as [s|s d o os last Done Tail IH]; intros Check.
  - split; [constructor|]. split; [reflexivity|]. split; [|exact Check].
    apply same_store; [exact (nested_clock _ Check)|reflexivity|lia].
  - destruct s as [V m].
    destruct (nested_execution E low under args im V m p q M n a b R x l D y r t u Check)
      as (z & _ & Unique & Exit & Next).
    specialize (Unique d o Done). subst z.
    destruct (exit_storage _ _ _ _ _ _ _ _ _ Exit) as [Keep Step].
    destruct (IH Next) as [Safe [Memory [Later Last]]].
    split.
    + constructor; [|exact Safe]. destruct o;
        [exact (proj2 Exit)|exact (proj2 Exit)|contradiction|contradiction].
    + split; [exact (eq_trans Memory Keep)|].
      exact (conj (store_trans _ _ _ Step Later) Last).
Qed.

Theorem retries_exist : forall count s, observed_nested s ->
  exists os last, attempts E (RLoc p) (RLoc q) s os last /\ length os = count.
Proof.
  induction count as [|count IH]; intros [V m] Check.
  - exists [],(State V m). split; [constructor|reflexivity].
  - destruct (nested_execution E low under args im V m p q M n a b R x l D y r t u Check)
      as (o & (d & End) & _ & _ & Next).
    destruct (IH _ Next) as (os & last & Tail & Count).
    exists (o::os),last. split; [exact (NextAttempt _ _ _ _ d _ _ _ (End d (le_n d)) Tail)|].
    cbn [length]. now rewrite Count.
Qed.

Theorem nested_payload : forall s os last returned payload,
  observed_nested s -> attempts E (RLoc p) (RLoc q) s os last ->
  In (Returned returned (expression_success payload)) os ->
  payload = enc_expression (subtract_rows D R) (x-y) /\ difference_fits R D x y.
Proof.
  intros * Check Run Found. pose proof (proj1 (nested_history _ _ _ Check Run)) as Safe.
  rewrite Forall_forall in Safe. specialize (Safe _ Found).
  destruct Safe as [[Payload [Fit _]]|[err [Bad _]]]; [|discriminate Bad].
  split; [now injection Payload|exact Fit].
Qed.

Theorem nested_replay_at : forall V m pre post returned payload last,
  observed_nested (State V m) ->
  attempts E (RLoc p) (RLoc q) (State V m) (pre ++ Returned returned (expression_success payload)::post) last ->
  exists k depth,
    m <= k /\ k <= next returned /\ next returned <= next last /\
    attempts E (RLoc p) (RLoc q) (State V m) pre (State V k) /\
    builder_subtract E (RLoc p) (RLoc q) depth (State V k) =
      Some (Returned returned (expression_success payload)) /\
    attempts E (RLoc p) (RLoc q) returned post last /\
    forall sc env, wp (copy_local E a)
      (fun s z => exists t',
        z = RVal (VObj s_table [(s_root,owner_of t')]) /\ copy_of t t' /\ rows t' = enc_terms R /\
        nested_run E r im sc env b u V k R D x y payload s t')
      (fun s e => memory s = M /\ only_allocation e) (State M n).
Proof.
  intros * Check Run.
  destruct (attempt_split _ _ _ _ _ _ _ _ Run) as ([W k] & depth & Head & At & Tail).
  destruct (nested_history _ _ _ Check Head) as [_ [Keep [First Ready]]].
  cbn [memory] in Keep. subst W.
  destruct (nested_execution E low under args im V k p q M n a b R x l D y r t u Ready)
    as (o & _ & Unique & Exit & Next).
  specialize (Unique depth _ At). subst o.
  destruct (exit_storage _ _ _ _ _ _ _ _ _ Exit) as [_ [Middle _]].
  destruct (nested_history _ _ _ Next Tail) as [_ [_ [End _]]].
  exists k,depth. split; [exact (proj1 First)|]. split; [exact Middle|]. split; [exact (proj1 End)|].
  split; [exact Head|]. split; [exact At|]. split; [exact Tail|]. intros sc env.
  exact (proj2 (proj2 (proj2 (nested_replay E low under args im V k p q M n a b R x l D y r t u
    depth returned payload sc env Ready At)))).
Qed.
End Repeated.
