(* Public execution from a checked caller image. A captured run
   can be observed at any completed depth. A selected run is observed
   at completion. The plan carries choices, never an outcome. *)
From Stdlib Require Import List Arith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxLogic
  NativeCxxOperandSelection NativeKernelEncoding NativeKernelObjects KernelEntry NativeObligations
  NativeKernelSoundness NativeKernelInterleavedGuards NativeKernelSystemFrame
  NativeKernelUniversalPublication NativeKernelLivePublication NativeKernelCallerLifetime
  NativeKernelArgumentOwners NativeKernelObservedInputs NativeKernelImageStorage
  NativeKernelMemoryEntry NativeKernelPublicHistory NativeKernelSystemPublication
  NativeKernelPublicStack.
Import ListNotations.
Local Open Scope nat_scope.

Inductive call_plan :=
| Captured
| Selected (linear : option linear_order)
    (pick tables traversal choices queries inner validate bind : selection) (types : entry_types).

Definition execute plan c :=
  match plan with
  | Captured => public_entry c
  | Selected linear pick tables traversal choices queries inner validate bind types =>
      system_check linear pick tables traversal choices queries inner validate bind types c
  end.

Definition completed plan c o := ends (execute plan c) (before c) o.

Lemma plan_is_checked : forall plan c o, completed plan c o -> checked_run c o.
Proof.
  intros [|[linear|] pick tables traversal choices queries inner validate bind types] c o Done.
  - destruct Done as [d At]. apply (SourceDepth _ _ d). apply At. lia.
  - exact (SystemEnd _ _ linear pick tables traversal choices queries inner validate bind types Done).
  - exact (SelectedEnd _ _ pick tables traversal choices queries inner validate bind types Done).
Qed.

Lemma deterministic_plan : forall plan c o z, completed plan c o -> completed plan c z -> o = z.
Proof.
  intros * [d A] [k B]. specialize (A (d+k) ltac:(lia)). rewrite B in A by lia. now injection A.
Qed.

Definition stack_exit c im o :=
  let u := exit_state (before c) o in
  event_safe (c,o) /\ advances_store (before c) u /\
  memory u = memory (before c) /\ check_caller c im u = true.

Theorem execution_from_stack : forall c im, check_caller c im (before c) = true ->
  (forall plan, exists! o, completed plan c o) /\
  (forall o, checked_run c o <-> exists plan, completed plan c o) /\
  (forall o, checked_run c o -> stack_exit c im o).
Proof.
  intros c im Check. pose proof (caller_supplied _ _ Check) as Input.
  split.
  - intros plan. assert (Done : exists o, completed plan c o /\ public_exit c o).
    { destruct plan as [|linear pick tables traversal choices queries inner validate bind types].
      - exact (captured_supplied c Input).
      - exact (system_supplied c Input linear pick tables traversal choices queries inner validate bind types). }
    destruct Done as [o [End _]]. exists o. split; [exact End|].
    intros z. exact (deterministic_plan _ _ _ _ End).
  - split.
    + intros o. split.
      * intros Run. destruct Run as [d R|pick tables traversal choices queries inner validate bind types R
          |linear pick tables traversal choices queries inner validate bind types R].
        -- exists Captured. exact (proj1 (finished_entry c o Input d R)).
        -- exists (Selected None pick tables traversal choices queries inner validate bind types). exact R.
        -- exists (Selected (Some linear) pick tables traversal choices queries inner validate bind types). exact R.
      * intros [plan Done]. exact (plan_is_checked plan c o Done).
    + intros o Run. destruct (proj1 (caller_exact c im) Check) as [Live View].
      assert (Owners : backed c (stack_objects c (before c))).
      { apply inputs_exact. now exists im. }
      destruct (check_event _ _ _ Live Owners Run) as [Event Step].
      pose proof Event as (_ & _ & _ & _ & [Same _] & _).
      split; [exact Event|]. split; [exact Step|]. split; [exact Same|].
      exact (check_after_clock _ _ _ _ Check Same (proj1 Step)).
Qed.

(* This projection is independent of the call plan and whether a
   second schedule rejects, raises or successfully publishes. *)
Theorem checked_publication : forall c im t r p,
  check_caller c im (before c) = true -> checked_run c (Returned t r) ->
  verdict_of r = Publishes p ->
  publication c t r p /\ check_caller c im t = true /\
  forall u v q, checked_run c (Returned u v) -> verdict_of v = Publishes q -> r = v /\ p = q.
Proof.
  intros * Check Run Pub.
  destruct (proj2 (proj2 (execution_from_stack _ _ Check)) _ Run) as (Event & _ & _ & Ready).
  destruct Event as (_ & _ & _ & _ & _ & _ & Publish & _).
  split; [exact (Publish _ _ _ eq_refl Pub)|]. split; [exact Ready|].
  intros u v q Other Verdict.
  destruct (publications_identical _ _ _ _ _ _ _ (caller_supplied _ _ Check) Run Pub Other Verdict)
    as [Same [Goal _]]. auto.
Qed.
