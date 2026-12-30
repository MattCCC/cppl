(* A wrap variable is past every index in the copied operand. Both
   insertion methods therefore allocate exactly one new last row. *)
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
From CppL Require NativeKernelLinearSteps NativeKernelLogic.
From CppL Require Import NativeUnrTableNaturalInsert NativeUnrTablePathSingleton
  NativeUnrTableSubtractLoop NativeUnrTableSubtractResult NativeUnrTableSubtractCopy
  NativeUnrTableSubtractRelease NativeUnrTablePathRangeInsert.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.


Definition reduced_rows (rs : list (nat * Z)) (ix : nat) (z : Z) (answer : ending rv) :=
  match answer with Normal _ => rs ++ [(ix,z)] | Thrown _ => rs end.

Lemma beyond_rank : forall keys ix j found,
  Forall (fun n => n < ix) keys -> stands keys ix j found ->
  found = false /\ j = List.length keys.
Proof.
  intros * Below (Bound & _ & Rank).
  destruct found.
  - pose proof (proj1 (Forall_forall _ _) Below ix (nth_error_In _ _ Rank)) as Bad. exact (False_rect _ (Nat.lt_irrefl _ Bad)).
  - split; [reflexivity|]. destruct (skipn j keys) as [|k ks] eqn:After.
    + pose proof (length_skipn j keys). rewrite After in H. cbn in H. lia.
    + pose proof (proj1 (Forall_cons_iff _ _ _) Rank) as [Later _].
      assert (In : List.In k keys).
      { rewrite <- (firstn_skipn j keys),After. apply in_or_app. right. now left. }
      pose proof (proj1 (Forall_forall _ _) Below k In) as Early. exact (False_rect _ (Nat.lt_asymm _ _ Early Later)).
Qed.

Definition placed_rows (rs : list (nat * Z)) (j ix : nat) (z : Z) (answer : ending rv) :=
  match answer with Normal _ => insert_at j (ix,z) rs | Thrown _ => rs end.

Lemma place_missing : forall E h cq t rs keys ix z ns full physical t' res p rank {tag : nat},
  table_in (memory (blocks h)) cq tag t ->
  table_in (memory (blocks full)) cq tag t' ->
  rows t = enc_terms rs -> (forall j hit, stands keys ix j hit -> hit = false /\ j = rank) ->
  ends_alike t' p physical res ->
  put_natural E T_terms ix (V_wide z) (fun a => HVal (emplaced (Some (at_cell a)) 0))
    made_answer h cq tag t keys ns full physical ->
  let c := next (client h) in
  ns = [Acquired c [Row (i_key T_terms) (i_value T_terms)]
    (serve E c 0 [Row (i_key T_terms) (i_value T_terms)])] /\
  next (client full) = S c /\ rows t' = enc_terms (placed_rows rs rank ix z res).
Proof.
  intros * Before After Rows Rank Same (_ & _ & _ & _ & j & Put) c.
  destruct Put as [(a & At & _)|(At & Paid & Clock & Insert)].
  { now discriminate (proj1 (Rank _ _ At)). }
  destruct (Rank _ _ At) as [_ ->].
  split; [exact Paid|]. split; [now rewrite Clock|].
  destruct (serve E (next (client h)) 0 [Row (i_key T_terms) (i_value T_terms)]).
  - destruct Insert as [-> Blocks]. destruct res; [contradiction|].
    rewrite Blocks in After. pose proof (read_table_exact _ _ _ _ After) as Read.
    rewrite (read_table_exact _ _ _ _ Before) in Read. injection Read as <-. exact Rows.
  - destruct Insert as (-> & _ & _ & _ & out & (_ & _ & Table & _) & Added & _).
    destruct res; [|contradiction]. pose proof (read_table_exact _ _ _ _ After) as Read.
    rewrite (read_table_exact _ _ _ _ Table) in Read. injection Read as <-.
    rewrite Added,Rows,NativeKernelLinear.insert_terms. reflexivity.
Qed.

Lemma reduced_append : forall E h cq t rs ix z ns full physical t' res p {tag : nat},
  table_in (memory (blocks h)) cq tag t ->
  table_in (memory (blocks full)) cq tag t' ->
  rows t = enc_terms rs -> Forall (fun n => n < ix) (map fst rs) ->
  ends_alike t' p physical res ->
  put_natural E T_terms ix (V_wide z) (fun a => HVal (emplaced (Some (at_cell a)) 0))
    made_answer h cq tag t (map fst rs) ns full physical ->
  let c := next (client h) in
  ns = [Acquired c [Row (i_key T_terms) (i_value T_terms)]
    (serve E c 0 [Row (i_key T_terms) (i_value T_terms)])] /\
  next (client full) = S c /\ rows t' = enc_terms (reduced_rows rs ix z res).
Proof.
  intros * Before After Rows Below Same Put c.
  destruct (place_missing E h cq t rs (map fst rs) ix z ns full physical t' res p
    (List.length (map fst rs)) Before After Rows (fun j hit => beyond_rank _ _ j hit Below)
    Same Put) as (Cost & Clock & End).
  split; [exact Cost|]. split; [exact Clock|].
  destruct res; [|exact End]. cbn [placed_rows] in End.
  now rewrite length_map,NativeKernelLinearSteps.insert_last in End.
Qed.

Definition reduced_call put a q z k :=
  Invoke (range_method put) (inserting (result_terms a) q [RVal (V_wide z)]) k.

Lemma reduced_arguments : forall M put z, fits_wide z ->
  insert_arguments T_terms M (range_method put) [RVal (V_wide z)] (V_wide z) (V_wide z).
Proof.
  intros * Fit. destruct put; [apply EmplaceValue|apply TryValue].
  - exact (simple_wide _ Fit).
  - exact (proj1 (simple_wide _ Fit)).
Qed.

Definition reduced_expression op ix z (answer : ending rv) :=
  match answer with Normal _ => Linear.eplus op ix z | Thrown _ => op end.

Definition reduced_segment i plan sigma own h k K M c fresh cq t a q ix rs x z put op :=
  let L := working a M 0 rs x in let cmd := reduced_call put a q z k in
  let stored := HStore (State [] c) (State L c) (State (memory (blocks fresh)) (next (blocks fresh))) (operation fresh) (asked fresh) in
  let node := at_host i sigma own h cmd K in
  let site := (sigma,Running cmd K (State L c)) in
  let before := Site (result_terms a) cq (autos fresh) (State (memory (blocks fresh)) (next (blocks fresh))) (operation fresh) (asked fresh) in
  exists full physical es fs ns held result t' gen keys,
    let each := reduced_rows rs ix z result in
    let N := working a M gen each x in
    let ready := response_point (actual i) sigma own held k K result 0 in
    let target := (sigma,ends k K (State N (S c)) result) in
    let after := Site (result_terms a) cq (autos fresh) (blocks full) (operation full) (asked full) in
    walk segment event segment_step (AtSite before node) fs (AtClient after ready) /\
    Forall defined fs /\ requests fs = requests es /\ requests es = [(c,0,[Row (i_key T_terms) (i_value T_terms)])] /\
    truns (actual i) kernel_special
      (TRunning (TCall false T_terms (range_method put) (insertion cq q [RVal (V_wide z)]) TReturn) [] stored)
      fs ns (table_end full physical) /\
    put_natural (actual i) T_terms ix (V_wide z)
      (fun a => HVal (emplaced (Some (at_cell a)) 0)) made_answer
      stored cq 0 t (map fst rs) ns full physical /\
    ends_alike t' (stamped gen (result_terms a)) physical result /\
    next (client full) = S c /\ NativeUnrTableStack.charged (actual i) result (requests es) /\
    through_call i site (table_reply i plan) es target /\ client_at i ready target /\
    natural_table T_terms full cq 0 t' keys /\ holds_terms (memory (blocks full)) t' each /\
    expr_same each x (reduced_expression op ix z result) /\
    forall r, released (actual i) full cq t' r.

Theorem reduced_insert : forall i plan sigma own h k K M c fresh cq t a q ix rs x z put op,
  let L := working a M 0 rs x in let cmd := reduced_call put a q z k in
  let site := (sigma,Running cmd K (State L c)) in
  natural_table T_terms fresh cq 0 t (map fst rs) -> rows t = enc_terms rs ->
  expr_same rs x op -> rows_fit rs -> Linear.bounded ix op ->
  fetch L q = Some (V_index ix) -> fits_index ix -> fits_wide z ->
  client_at i (at_host i sigma own h cmd K) site ->
  reduced_segment i plan sigma own h k K M c fresh cq t a q ix rs x z put op.
Proof.
  intros * Table Rows Same Fit Bounded Key Index Wide At.
  pose proof (NativeKernelLinearSteps.same_bounded _ _ _ _ Same Bounded) as Earlier.
  assert (Below : Forall (fun n => n < ix) (map fst rs))
    by (rewrite Forall_map; now apply every_forall).
  pose proof (working_map a M 0 rs x c) as Map. rewrite <- Rows in Map.
  set (stored := HStore (State [] c) (State L c) (State (memory (blocks fresh)) (next (blocks fresh))) (operation fresh) (asked fresh)).
  assert (Natural : natural_table T_terms stored cq 0 t (map fst rs)) by exact Table.
  assert (Own : own_object (result_terms a))
    by (split; [reflexivity|constructor; [eexists; reflexivity|constructor]]).
  destruct (insert_segment i plan (autos fresh) T_terms sigma own h k K L c (memory (blocks fresh))
    (next (blocks fresh)) (operation fresh) (asked fresh) cq 0 t (map fst rs) 0 (result_terms a) q ix
    (range_method put) [RVal (V_wide z)] (V_wide z) (V_wide z)
    Natural Map Own Key Index (reduced_arguments _ put _ Wide) (wide_coerces _ Wide) At)
    as (full & physical & es & body & ns & saved & N & f & result & t' & keys & gen &
      Walk & Safe & Costs & Alike & _ & _ & _ & _ & Clock & Later & Charge &
      Through & Ready & New & Field & Written & Body & Put & _).
  destruct (reduced_append _ stored _ _ rs _ _ _ _ _ _ _ _
    (proj1 (proj2 (proj2 Table))) (proj1 (proj2 (proj2 New))) Rows Below Alike Put)
    as (Spent & Tick & WrittenRows).
  assert (Cost : f = S c) by exact (eq_trans (eq_sym Clock) Tick). clear Clock. subst f.
  pose proof (closed_term _ _ _ _ _ _ Body) as Exit.
  pose proof (truns_questions _ _ _ _ _ _ Exit) as Bill. rewrite Spent in Bill.
  pose proof (saved_working a M 0 rs x _ _ _ N gen t' _ _ Written Field WrittenRows) as Store. subst N.
  assert (Updated : rows_fit (reduced_rows rs ix z result)).
  { destruct result; [|exact Fit]. apply NativeKernelLogic.every_app; [exact Fit|exact (conj Index Wide)]. }
  pose proof (held_table _ _ _ _ _ _ New WrittenRows Updated) as Held.
  exists full,physical,es,(body ++ [exit_event physical]),ns,(at_clock saved (S c)),result,t',gen,keys.
  split; [exact Walk|]. split; [exact Safe|]. split; [exact (eq_sym Costs)|].
  split; [exact (eq_trans Costs Bill)|]. split; [exact Exit|]. split; [exact Put|]. split; [exact Alike|].
  split; [exact Tick|]. split; [now rewrite Costs|]. split; [exact Through|]. split; [exact Ready|].
  split; [exact New|]. split; [exact Held|]. split.
  - destruct result; [exact (NativeKernelLinearSteps.same_plus _ _ _ _ _ Same Earlier)|exact Same].
  - intro r. exact (release_result _ _ _ _ _ _ r New Held).
Qed.
