From Stdlib Require Import List ZArith Lia.
From CppL Require Import Syntax NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames
  NativeCxxHeap NativeCxxHeapLogic NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelValues NativeKernelTrees NativeKernelInterface NativeKernelFrameBuffer
  NativeKernelFrameBufferSteps NativeKernelFrameBufferHistory NativeKernelFrameBufferIsolation
  NativeKernelFrameBufferEdits NativeKernelFrameBufferSequence NativeKernelFrameBufferShared
  NativeKernelFrameBufferContext NativeKernelFrameBufferExternal NativeKernelFrameBufferViews
  NativeKernelFactObjects NativeKernelFactActions.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition actions n := ReserveFacts :: map CopyFact (seq 0 n).

Inductive fact_steps fs : list value -> nat -> list fact_action -> list value -> nat -> Prop :=
| no_facts xs cap : fact_steps fs xs cap [] xs cap
| with_fact xs cap a ys size rest zs last :
    fact_change fs xs cap a ys size -> fact_steps fs ys size rest zs last ->
    fact_steps fs xs cap (a :: rest) zs last.

Lemma remaining_facts : forall fs ys xs,
  statements fs = xs ++ ys ->
  fact_steps fs xs (length fs) (map CopyFact (seq (length xs) (length ys)))
    (statements fs) (length fs).
Proof.
  intros fs ys. induction ys as [|y ys IH]; intros xs Eq.
  - rewrite app_nil_r in Eq. rewrite Eq. constructor.
  - cbn [length seq map]. eapply with_fact.
    + apply add_fact with (x := y). rewrite Eq, nth_error_app2, Nat.sub_diag by lia. reflexivity.
    + specialize (IH (xs ++ [y]) ltac:(now rewrite <- app_assoc)).
      rewrite length_app, Nat.add_1_r in IH. exact IH.
Qed.

Lemma collection_path : forall fs,
  fact_steps fs [] 0 (actions (length fs)) (statements fs) (length fs).
Proof.
  intros fs. eapply with_fact; [constructor|].
  pose proof (remaining_facts fs (statements fs) [] eq_refl) as All.
  unfold statements in All. rewrite !length_map in All. exact All.
Qed.

(* Copying into reserved space may take a checker tick without an
   allocation. Only the element's own requests advance the source clock. *)
Inductive fact_times E size : list fact_action -> nat -> nat -> list event -> Prop :=
| no_ticks n : fact_times E size [] n n []
| ticks a rest n i l es more :
    action_time E size a n i es -> fact_times E size rest i l more ->
    fact_times E size (a :: rest) n l (es ++ more).

Lemma fact_bounds : forall E size ops n i es,
  fact_times E size ops n i es -> n <= i.
Proof.
  intros E size ops n i es Time. induction Time.
  - lia.
  - eapply Nat.le_trans; [eapply action_bound; eassumption|assumption].
Qed.

(* Both executions reach exactly the named failing call, after the
   successful prefix. The failed operation cannot mutate either heap. *)
Inductive fact_fault E size f : list fact_action -> fact_action ->
  state -> state -> state -> exception_kind -> state -> exception_kind -> Prop :=
| failure_here a s u t e v d :
    ends (source_action E size a) s (Raised t e) ->
    ends (checker_action E size f a) u (Raised v d) ->
    memory t = memory s -> memory v = memory u ->
    fact_fault E size f [] a s u t e v d
| failure_later b pre a s u si ui t e v d :
    ends (source_action E size b) s (Returned si (RVal VUnit)) ->
    ends (checker_action E size f b) u (Returned ui (RVal VUnit)) ->
    fact_fault E size f pre a si ui t e v d ->
    fact_fault E size f (b :: pre) a s u t e v d.

Definition complete_collection E fs k ops ys size n V m s :=
  exists es W, fact_times E (length fs) ops n (next s) es /\
    collected E fs k s (State W (m + length es)) ys size /\
    forall f, covers f m es ->
      wp (run_edits (checker_action E (length fs) f) ops)
        (fun v _ => v = State W (m + length es)) (fun _ _ => False) (State V m).

Definition short_collection E fs k xs cap ops ys size M n V m s e :=
  exists pre bad rest before room after limit es W,
    ops = pre ++ bad :: rest /\ fact_steps fs xs cap pre before room /\
    fact_change fs before room bad after limit /\ fact_steps fs after limit rest ys size /\
    fact_times E (length fs) (pre ++ [bad]) n (next s) es /\
    collected E fs k s (State W (m + length es)) before room /\
    forall f, covers f m es ->
      wp (run_edits (checker_action E (length fs) f) ops) (fun _ _ => False)
        (fun v d => v = State W (m + length es) /\ same_allocation (Some e) (Some d) /\
          fact_fault E (length fs) f pre bad (State M n) (State V m) s e v d)
        (State V m).
