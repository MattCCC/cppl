From Stdlib Require Import List ZArith Arith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeKernelObjects NativeKernelEncoding NativeKernelInterface NativeKernelLinearState NativeKernelOrderedTable
  NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform
  NativeUnrKernelMembers NativeUnrPlatforms NativeUnrBufferMachine
  NativeUnrTableLogic NativeUnrTableMachine NativeUnrTableTree NativeUnrTableProjection NativeUnrTableSearch
  NativeUnrTablePickedHost NativeUnrTablePicks NativeUnrTableRangeSteps NativeUnrSpecialSource
  NativeUnrTableSites NativeUnrTableStored NativeUnrTableBuilder NativeUnrTableBirth NativeUnrTableDepth
  NativeUnrTableRegistrationNext NativeUnrTablePathRanges NativeUnrTableValueLookup
  NativeUnrTablePathState NativeUnrTablePathRecurse NativeUnrTableBuildLinks NativeUnrTableBuildOperand
  NativeUnrTableCompared NativeUnrTableExecution NativeUnrTablePathCoverage.
From CppL Require NativeCxxLogic NativeKernelLinear Linear NativeUnrBufferEndpoint NativeUnrBufferHost.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Abbreviation reached i := (reaches drawing reply event count (stepping i)).

(* The original sites use slots 0 and 1 for divisions and variables.
   Place the cache and range headers above them. All four links start
   with the same block memory and the same fresh address. *)
Theorem builder_tables_created : forall i init old sigma own h k ret K M c pc pl ps goal facts kind current
    q first count ds L G,
  let run := declaring_builder pc pl ps goal facts kind current k ret in
  let start := (sigma,Running run K (State M c)) in
  let initial := at_host i sigma own h run K in
  ready i -> owed i -> fit (environment i) -> reached i old (begun i init) start ->
  client_at i initial start ->
  NativeKernelInterface.context_at M (RLoc pc) ds -> limits_at M (RLoc pl) L -> locals_at M (RLoc ps) G ->
  fetch M ps = Some (VSpan q first count) ->
  let v := empty_builder pc pl q first count in
  let a := S (S (S (S c))) in
  let after := memory (born v (State M a)) in
  let call := builder_live pc pl ps goal facts k ret (at_cell a) in
  let frames := Automatic a :: K in
  let target := (sigma,Running call frames (State after (S a))) in
  let nodes := blocks (Nat.iter 4 (placed (table_object Leaf)) (header_storage (S a))) in
  NativeKernelLinear.builder_at after a ds L G fuel_bound Linear.empty /\
  builder_links a after 1 0 0 0 2 0 3 0 /\
  (forall j, j < 4 -> table_in (memory nodes) j 0 Leaf) /\
  exists es entry, let last := at_host i sigma own entry call frames in
    client_at i last target /\
    walk NativeUnrBufferEndpoint.point event non_table_step initial es last /\
    forall plan, through_call i start (table_reply i plan) es target /\
      resumed_execution i init old start initial plan es sigma own entry
        (fun _ => call) frames after (S a) (Normal (RVal VUnit)).
Proof.
  intros i init old sigma own h k ret K M c pc pl ps goal facts kind current
    q first count ds L G run start initial Ready Ow Fit Past Client Context Limits Locals Span
    v a after call frames target nodes.
  destruct (builder_ready i sigma own h k ret K M c pc pl ps goal facts kind current
    q first count ds L G Client Context Limits Locals Span) as (Builder & es & entry & Walk & All).
  destruct (All (fun _ => 0)) as (_ & Seen & _ & _ & Vars).
  set (base := Nat.iter 2 (placed (table_object Leaf)) (header_storage (S a))).
  set (extended := placed (table_object Leaf) base).
  destruct (cache_birth (actual i) base M a pc pl q first count (proj1 (proj2 Vars)))
    as (_ & _ & Small & Cache).
  destruct (ranges_birth (actual i) extended M a pc pl q first count Small)
    as (_ & _ & Below & Ranges).
  assert (Tables : forall j, j < 4 -> table_in (memory nodes) j 0 Leaf).
  { intros [|[|[|[|j]]]] Bound; try lia.
    all: split;[reflexivity|];split;[exact I|];split;[constructor;[intro Bad;inversion Bad|constructor]|];
      split;exact I. }
  split;[exact Builder|]. split.
  - exists (memory nodes),(next nodes),Leaf,nodes,Leaf,(memory nodes),(next nodes),Leaf,
      (memory nodes),(next nodes),Leaf.
    split;[exact (conj (Tables 1 ltac:(lia)) (conj Below (proj2 (proj2 Vars))))|].
    split;[exact (Tables 0 ltac:(lia))|]. split;[exact Below|]. split.
    + unfold after,fetch. change (root (divisions_field a)) with a.
      cbn [born memory next lookup]. now rewrite Nat.eqb_refl.
    + split.
      * split;[exact (Tables 2 ltac:(lia))|]. split;[exact Below|].
        destruct Cache as (rs & Keep & Read).
        exists rs. split;[|exact Read].
        exact (values_kept_over _ [(3,Cell 0 (table_object Leaf))] _ _ _ Small
          ltac:(intros c' [<-|[]];apply Nat.le_refl) Keep).
      * exact (conj (Tables 3 ltac:(lia)) (conj Below Ranges)).
  - split;[exact Tables|]. exists es,entry. split;[exact Seen|].
    split;[exact Walk|].
    intro plan. pose proof (proj1 (All plan)) as Through. split;[exact Through|].
    eapply resume_copy;[exact Ready|exact Ow|exact Fit|exact Past| |exact Through|exact Seen|].
    + apply followed_copy. exists es. split;[exact (physical_client _ _ _ Walk)|reflexivity].
    + intros e Bad. discriminate.
Qed.
