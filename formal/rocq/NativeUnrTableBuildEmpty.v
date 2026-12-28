From Stdlib Require Import List String Bool ZArith Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxSemantics
  NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelInterface NativeKernelLinearState NativeKernelOrderedTable
  NativeUnrTarget NativeUnrMachine NativeUnrLibrary NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform
  NativeUnrKernelMembers NativeUnrPlatforms NativeUnrBufferMachine NativeUnrTableStored
  NativeUnrTableMachine NativeUnrTableTree NativeUnrTableLogic NativeUnrTableSearch NativeUnrTableAgreement
  NativeUnrTablePickedHost NativeUnrTableCallbacks NativeUnrTableProjection NativeUnrTablePicks
  NativeUnrSpecialSource NativeUnrSpecialCode NativeUnrTableQuestions NativeUnrTableMembers
  NativeUnrTableSites NativeUnrTableCode NativeUnrTableTurns.
From CppL Require Syntax NativeCxxLogic NativeCxxHeapLogic NativeKernelLinear NativeKernelTrees NativeKernelValues NativeKernelLinearMembers
  NativeUnrBufferEndpoint NativeUnrBufferHost NativeUnrBufferEvidence NativeKernelLinearRanges
  NativeUnrBufferJoin NativeUnrBufferSteps NativeUnrBufferSource NativeUnrBufferClient
  NativeCxxOperands NativeUnrMarks NativeUnrRun NativeUnrRunWithin NativeUnrSource
  NativeUnrTableInsert NativeUnrTableStack NativeUnrTableStable NativeKernelLinearValues NativeUnrOpaque
  NativeUnrTableRank NativeUnrTableValues NativeCxxInteger NativeCxxMaps NativeUnrTableBound NativeCxxOrderBridge NativeUnrCalls NativeUnrBufferTags.
From CppL Require Import NativeUnrTableDispatch NativeUnrTableSource
  NativeUnrTablePathStep NativeUnrTableClientPath NativeUnrTableRangeSteps.
From CppL Require Import NativeUnrTableSubtractRange NativeUnrTableSubtractText NativeUnrTableSubtractCopy NativeUnrTableQueries.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.

(* An allocation-free part of the caller may itself invoke empty().
   Each visit runs a table segment at the receiver. *)
Definition reads_to i u sigma own cmd K s dest F t :=
  let origin := (sigma,Running cmd K s) in let target := (sigma,Running dest F t) in
  forall h, client_at i (at_host i sigma own h cmd K) origin ->
  exists es events final,
    physical_path (at_host i sigma own h cmd K) events (at_host i sigma own final dest F) /\
    requests es = [] /\ requests events = [] /\
    through_call i origin (table_reply i u) es target /\
    client_at i (at_host i sigma own final dest F) target.

Lemma reads_client : forall i u sigma own cmd K s dest F t,
  passage (actual i) [] (Running cmd K s) (Running dest F t) ->
  reads_to i u sigma own cmd K s dest F t.
Proof.
  intros i u sigma own cmd K [M n] dest F t Text. cbv beta delta [reads_to]. intros origin target h At.
  assert (Before : through_call i origin (table_reply i u) [] origin)
    by (apply keep_course; [constructor|intros [Bad|Bad]; discriminate]).
  destruct (client_progress i origin [] u sigma own h cmd K M n (fun _ => dest) F t
    (Normal (RVal VUnit)) [] Before At Text) as (es & events & final & No & Free & Walk & Run & Linked).
  exists es,events,final. split; [now apply physical_client|exact (conj No (conj Free (conj Run Linked)))].
Qed.

Lemma reads_join : forall i u sigma own cmd K s mid L r dest F t,
  reads_to i u sigma own cmd K s mid L r ->
  reads_to i u sigma own mid L r dest F t ->
  reads_to i u sigma own cmd K s dest F t.
Proof.
  intros * First Next. cbv beta delta [reads_to]. intros origin target h At.
  destruct (First h At) as (es & fs & middle & Walk & No & Free & Run & Back).
  destruct (Next middle Back) as (more & tail & final & Leave & No' & Free' & Last & Linked).
  exists (es ++ more),(fs ++ tail),final.
  split; [eapply physical_join; eassumption|].
  split; [unfold requests in *; now rewrite flat_map_app,No,No'|].
  split; [unfold requests in *; now rewrite flat_map_app,Free,Free'|]. split; [|exact Linked].
  apply keep_course; [eapply course_app; [exact (proj1 Run)|exact (proj1 Last)]|intros [Bad|Bad]; discriminate].
Qed.

Lemma empty_at : forall i u sigma own p rs x k K M n D donor,
  fetch M p = Some (enc_expression rs x) ->
  holds_terms (memory (blocks D)) donor rs ->
  NativeCxxLogic.below (next (blocks D)) (memory (blocks D)) ->
  reads_to i u sigma own (Invoke 132 [RLoc (terms_member p)] k) K (State M n)
    (k (RVal (VBool (Nat.eqb (List.length rs) 0)))) K (State M n).
Proof.
  intros * Read Held Low. cbv beta delta [reads_to]. intros origin target h At.
  pose proof (local_header _ _ _ Held (unique_terms _ _ _ Held) Low) as (_ & _ & Input & _).
  destruct (receiver_terms _ _ _ _ n Read) as (g & Map).
  pose proof Held as (_ & _ & _ & Rows & _).
  assert (Len : List.length (enc_terms rs) = List.length (cells donor))
    by (rewrite <- Rows; apply NativeUnrTableInsert.rows_cells).
  set (init := placed (table_object donor) D).
  destruct (query_segment i u sigma T_terms (enc_terms rs) g (terms_member p) M n 132 donor
    (next (blocks D)) 0 (State M n) (memory (blocks init)) (next (blocks init)) (operation init) (asked init)
    k K own h (or_introl eq_refl) Len Map Input At)
    as (events & es & Walk & Defined & Free & No & Run & Linked).
  assert (Result : query_result 132 donor g (terms_member p) =
      RVal (VBool (Nat.eqb (List.length rs) 0))).
  { unfold query_result. rewrite <- Len. unfold enc_terms. now rewrite length_map. }
  rewrite Result in Walk,Run,Linked.
  exists es,events,(at_clock h n). split; [exact (physical_member _ _ _ _ _ Walk)|].
  exact (conj No (conj Free (conj Run Linked))).
Qed.

(* The load of varying and the call on lhs may be sequenced in either
   order. They can lead to different continuations at the query. Require
   only that each order reaches the same next invocation and state. *)
Lemma reads_either_order : forall i u sigma own k K s dest F t,
  (forall n, reads_to i u sigma own (k n) K (tick s) dest F t) ->
  reads_to i u sigma own (Choose k) K s dest F t.
Proof.
  intros * Branch. cbv beta delta [reads_to]. intros origin target h At.
  assert (Turn : forall policy,
    client_trace (NativeCxxOrderBridge.turning (actual i) policy)
      (Running (Choose k) K s) [Tick] (Running (k (policy (next s))) K (tick s))).
  { intros. econstructor; [split; [reflexivity|intros; exact (conj I eq_refl)]|intros; reflexivity|constructor]. }
  destruct At as ((_ & Seen) & (G & Lead & Accounts & Tags) & _).
  pose proof (Turn (turn (actual i))) as First.
  replace (NativeCxxOrderBridge.turning (actual i) (turn (actual i))) with (actual i) in First
    by (generalize (actual i); intros []; reflexivity).
  destruct (replayed _ _ _ _ First I sigma own h Seen Tags)
    as (middle & Walk & _ & Visible & Marked).
  assert (Earlier : forall a, own a = true -> a < next s).
  { inversion Seen; subst. match goal with Tidy : NativeUnrBufferHost.tidy _ _ _ |- _ => exact (proj2 Tidy) end. }
  assert (Ready : forall n, client_at i (at_host i sigma own middle (k n) K)
      (sigma,Running (k n) K (tick s))).
  { intro n. destruct (trace_grants i (fun _ => n) _ _ _ (Turn _) I own G sigma Lead Accounts Tags Earlier)
      as (J & Reached & Charged).
    refine (conj (conj eq_refl _) (conj _ I)).
    - inversion Visible; subst.
      replace (tick s) with (NativeUnrBufferMachine.view NativeUnrBufferSource.kernel_anatomy own middle)
        by (unfold tick,NativeUnrBufferMachine.view; f_equal; assumption).
      constructor. assumption.
    - exists J. exact (conj Reached (conj Charged Marked)). }
  destruct (Branch (u (next s)) middle (Ready _)) as (es & _ & _ & _ & No & _ & Source & _).
  destruct (Branch (turn (actual i) (next s)) middle (Ready _)) as (_ & fs & final & Path & _ & Free & _ & Back).
  exists (Tick :: es),(Tick :: fs),final.
  split; [exact (physical_join _ _ _ _ _ (physical_client _ _ _ Walk) Path)|].
  split; [exact No|]. split; [exact Free|]. split; [|exact Back].
  apply keep_course; [|intros [Bad|Bad]; discriminate].
  eapply course_app with (es := [Tick]); [exact (trace_course _ _ _ _ _ (Turn u) sigma)|exact (proj1 Source)].
Qed.
