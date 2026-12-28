(* Builder::define_conversion uses try_emplace and emplace on the same
   range map. Their argument syntax differs, but they leave the same
   physical table and evaluator relation on each return or refusal. *)
From Stdlib Require Import List String Bool ZArith Arith Lia Sorting.Sorted.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxSemantics
  NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelInterface NativeKernelLinearState NativeKernelOrderedTable
  NativeUnrTarget NativeUnrMachine NativeUnrLibrary NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform
  NativeUnrKernelMembers NativeUnrPlatforms NativeUnrBufferMachine NativeUnrTableStored
  NativeUnrTableMachine NativeUnrTableTree NativeUnrTableLogic NativeUnrTableSearch NativeUnrTableAgreement
  NativeUnrTableCompared NativeUnrTablePickedPolicy NativeUnrTablePickedWalk NativeUnrTableCallbacks
  NativeUnrTablePickedDivisions NativeUnrTablePickedHost NativeUnrTableProjection NativeUnrTablePicks
  NativeUnrTableBuilder NativeUnrTableBirth NativeUnrTableArguments NativeUnrTableDepth NativeUnrTableRegistration
  NativeUnrTableRegistrationInput NativeUnrTableRegistrationFlow NativeUnrTableRegistrationBound
  NativeUnrTableRegistrationClient NativeUnrTableRegistrationConstrain NativeUnrTableRegistrationTerms
  NativeUnrTableRegistrationHost NativeUnrTableRegistrationPhysical NativeUnrTableRegistrationNext
  NativeUnrTableClientPath
  NativeUnrSpecialSource NativeUnrSpecialCode NativeUnrTableQuestions NativeUnrTableMembers
  NativeUnrTableInsertCalls NativeUnrTableParked NativeUnrTableSites NativeUnrTableCode NativeUnrTableTurns.
From CppL Require Linear NativeCxxLogic NativeKernelLinear NativeKernelLinearValues
  NativeUnrBufferEndpoint NativeUnrBufferHost NativeUnrTableStack.
From CppL Require Import NativeUnrTableNaturalInsert NativeUnrTableSubtractBridge NativeUnrTablePathRanges
  NativeUnrTablePathRangeWrite NativeUnrTablePathSingleton.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.

Definition pair_value lo hi := VPair (V_wide lo) (V_wide hi).
Definition range_args (pair : bool) lo hi :=
  if pair then [RVal (pair_value lo hi)] else [RVal (V_wide lo);RVal (V_wide hi)].
Definition range_method (pair : bool) := if pair then 137%positive else 136%positive.
Definition range_call pair a q lo hi k :=
  Invoke (range_method pair) (inserting (ranges a) q (range_args pair lo hi)) k.

Lemma range_arguments : forall M pair lo hi,
  narrow lo -> narrow hi ->
  exists raw, insert_arguments T_ranges M (range_method pair) (range_args pair lo hi) raw (pair_value lo hi) /\
    coerce kernel_layout conversion_depth (i_value T_ranges) raw = Some (pair_value lo hi).
Proof.
  intros * Low High. destruct pair.
  - exists (pair_value lo hi). split.
    + apply EmplaceValue. apply simple_range.
    + apply range_coerces.
  - exists (VInit [V_wide lo;V_wide hi]).
    pose proof (NativeKernelLinearValues.narrow_wide _ Low) as Left.
    pose proof (NativeKernelLinearValues.narrow_wide _ High) as Right.
    split; [|exact (bounds_coerce _ _ Left Right)].
    refine (TryPair T_ranges M (RInt (KI 128)) (RInt (KI 128)) _ _ eq_refl
      (proj1 (simple_wide _ Left)) (proj1 (simple_wide _ Right)) eq_refl).
Qed.

Lemma range_effect : forall E h cq gq t keys ix lo hi ns full physical t' res p,
  table_in (memory (blocks h)) cq gq t ->
  table_in (memory (blocks full)) cq gq t' ->
  ends_alike t' p physical res ->
  put_natural E T_ranges ix (pair_value lo hi) (fun a => HVal (emplaced (Some (at_cell a)) 0))
    (fun a => HVal (emplaced (Some (at_cell a)) 1)) h cq gq t keys ns full physical ->
  range_answer ix lo hi keys t t' res.
Proof.
  intros * Before After Same (_ & _ & _ & _ & j & Put).
  assert (Kept : blocks full = blocks h -> t' = t).
  { intros Eq. rewrite Eq in After.
    pose proof (read_table_exact _ _ _ _ After) as Read.
    rewrite (read_table_exact _ _ _ _ Before) in Read. now injection Read. }
  destruct Put as [(a & At & _ & _ & _ & Blocks & ->)|(At & _ & _ & Insert)].
  - destruct res; [|contradiction]. exists j. left. split; [exact At|now rewrite (Kept Blocks)].
  - destruct (serve E (next (client h)) 0 [Row (i_key T_ranges) (i_value T_ranges)]).
    + destruct Insert as [-> Blocks]. destruct res; [contradiction|]. cbn [range_answer]. now rewrite (Kept Blocks).
    + destruct Insert as (-> & _ & _ & _ & tree & (_ & _ & Table & _) & Rows & _).
      destruct res; [|contradiction]. exists j. right. split; [exact At|].
      pose proof (read_table_exact _ _ _ _ After) as Read.
      rewrite (read_table_exact _ _ _ _ Table) in Read. injection Read as <-. exact Rows.
Qed.

Definition inserted_bounds i plan A sigma own h k K M c B m op part cq gq t a q ix pair lo hi ds limits G r St :=
  let stored := HStore (State [] c) (State M c) (State B m) op part in
  let cmd := range_call pair a q lo hi k in
  let node := at_host i sigma own h cmd K in
  let start := (sigma,Running cmd K (State M c)) in
  let before := Site (ranges a) cq A (State B m) op part in
  exists full physical es fs ns held N f result t' gen keys,
    let ready := response_point (actual i) sigma own held k K result 0 in
    let target := (sigma,ends k K (State N f) result) in
    let after := Site (ranges a) cq A (blocks full) (operation full) (asked full) in
    walk segment event segment_step (AtSite before node) fs (AtClient after ready) /\
    Forall defined fs /\ requests fs = requests es /\
    truns (actual i) kernel_special
      (TRunning (TCall false T_ranges (range_method pair) (insertion cq q (range_args pair lo hi)) TReturn) [] stored)
      fs ns (table_end full physical) /\
    put_natural (actual i) T_ranges ix (pair_value lo hi)
      (fun a => HVal (emplaced (Some (at_cell a)) 0)) (fun a => HVal (emplaced (Some (at_cell a)) 1))
      stored cq gq t keys ns full physical /\
    ends_alike t' (stamped gen (ranges a)) physical result /\
    next (client full) = f /\ c <= f /\
    NativeUnrTableStack.charged (actual i) result (requests es) /\
    through_call i start (table_reply i plan) es target /\ client_at i ready target /\
    range_link a N (memory (blocks full)) (next (blocks full)) cq gq t' /\
    (exists cell, N = update a cell M) /\
    NativeKernelLinear.builder_at N a ds limits G r (ranged St ix lo hi result).

Theorem range_segment : forall i plan A sigma own h k K M c B m op part cq gq t a q ix pair lo hi ds limits G r St,
  let cmd := range_call pair a q lo hi k in
  let start := (sigma,Running cmd K (State M c)) in
  NativeKernelLinear.builder_at M a ds limits G r St ->
  range_link a M B m cq gq t -> fetch M q = Some (V_index ix) -> fits_index ix ->
  narrow lo -> narrow hi ->
  client_at i (at_host i sigma own h cmd K) start ->
  inserted_bounds i plan A sigma own h k K M c B m op part cq gq t a q ix pair lo hi ds limits G r St.
Proof.
  intros * Builder Link Index Fit Low High At.
  destruct (range_ready _ _ _ _ _ _ _ _ _ _ _ _ Builder Link)
    as (g & rt & Map & _ & Rows & Keys & _).
  destruct Link as (Table & Earlier & Field).
  specialize (Map c). rewrite <- Rows in Map.
  set (stored := HStore (State [] c) (State M c) (State B m) op part).
  assert (Natural : natural_table T_ranges stored cq gq t (map fst rt))
    by exact (conj eq_refl (conj eq_refl (conj Table (conj Keys Earlier)))).
  destruct (range_arguments M pair lo hi Low High) as (raw & Args & Coerce).
  destruct (insert_segment i plan A T_ranges sigma own h k K M c B m op part cq gq t (map fst rt)
    g (ranges a) q ix (range_method pair) (range_args pair lo hi) raw (pair_value lo hi)
    Natural Map (ranges_owner a) Index Fit Args Coerce At)
    as (full & physical & es & body & ns & saved & N & f & result & t' & keys & gen &
      Walk & Safe & Costs & Same & _ & _ & _ & _ & Clock & Later & Charge &
      Through & Ready & (_ & _ & Next & _ & Bound) & New & Written & Body & Put & _).
  pose proof (range_effect _ stored _ _ _ _ _ _ _ _ _ _ _ _ _ Table Next Same Put) as Effect.
  pose proof (map_fetch _ _ _ _ _ New) as Read.
  exists full,physical,es,(body ++ [exit_event physical]),ns,(at_clock saved f),N,f,result,t',gen,(map fst rt).
  split; [exact Walk|]. split; [exact Safe|]. split; [exact (eq_sym Costs)|].
  split; [exact (closed_term _ _ _ _ _ _ Body)|]. split; [exact Put|]. split; [exact Same|].
  split; [exact Clock|]. split; [exact Later|]. split; [now rewrite Costs|].
  split; [exact Through|]. split; [exact Ready|]. split; [exact (conj Next (conj Bound Read))|].
  eapply builder_ranged; [exact Builder|exact Field|exact (proj1 Keys)|exact Fit|exact Low|exact High|
    exact Effect| |exact Read].
  unfold row_saved in Written. destruct (Nat.eqb gen g); [left|right]; exact (proj2 Written).
Qed.
