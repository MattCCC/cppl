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

From CppL Require Import NativeUnrTableBuildEmpty NativeUnrTableArguments.
From CppL Require Import NativeUnrTableStaticTypes NativeUnrTableStaticSites.
From CppL Require Linear Semantics.
From CppL Require Import NativeUnrTableStaticEntry NativeUnrTableStaticBounds.
From CppL Require NativeKernelLinearWrap.
From CppL Require NativeKernelLinearStatic NativeKernelLinearConstraints.
From CppL Require LinearCanonical.
From CppL Require Import NativeUnrTablePathRanges NativeUnrTableStaticMath.
Local Abbreviation actual i := (allocator (environment i)).
From CppL Require Import NativeUnrTableBuildWrapRange NativeUnrTableStaticRow.
Local Abbreviation iter q idx := (RVal (VIter q idx)).
Local Abbreviation turns := (NativeUnrSource.turns_over 123 125).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Abbreviation charged := NativeUnrTableStack.charged.
From CppL Require Import NativeUnrTableRegistrationConstrain.
From CppL Require Import NativeUnrTableStaticInvocation.
From CppL Require Import NativeUnrTableStaticProductRanges NativeUnrTableCache NativeUnrTablePathFind
  NativeUnrTableBuildWrapTools NativeUnrTableBuildPrefix NativeUnrTableBuildPrefixKey NativeUnrTableBuildPrefixFlow
  NativeUnrTableValueLookup NativeUnrTableRegistrationInput NativeUnrTableCompared.
From CppL Require NativeKernelOrderedTableCopy NativeKernelLinearMembers NativeKernelLinearLevels.
From CppL Require Import NativeUnrTableBuildEntry NativeUnrTableBuildText
  NativeUnrTableStaticProductEntry NativeUnrTableStaticProductHeader.
From CppL Require NativeUnrTableBirth Normalize NativeUnrTableBuildPrefixExit Linear LinearConsistency
  NativeKernelLinearConstraints.
Import BodySteps.
Local Opaque NativeUnrMarks.table_here NativeUnrMarks.declared_class NativeUnrMarks.table_entry
  NativeUnrMarks.given_here NativeUnrMarks.iterator_here NativeCxxInteger.convert.
Local Opaque static_math static_found static_body narrowed_start bounds_command.
Definition operand_miss i u origin initial own k K M n a arg ty ds limits G r St x w s B m cq gq t :=
  exists budget N f v d plan tau point fs es last prefix from_site,
    let key := key_cell v f in let L := prepared_memory (memory (frame_at a N n true)) f w s v in
    let F := prepared_stack f key (division_stack n k K) in
    let tail := cache_missing (prepared_env a arg ty n f key) (prepared_exit n) in
    let target := (tau,Running tail F (State L d)) in
    let dest := at_host i tau own last tail F in
    r = S budget /\ took_level a M r N /\ S (S n) <= f /\ S key <= d /\
    NativeKernelTrees.term_fits v /\ v = Normalize.norm (signature_of ds) (body_of ds) (S (max_term_depth limits)) x /\
    Linear.find_value (Linear.svalues St) w s v = None /\
    through_call i origin (table_reply i u) prefix from_site /\ client_at i point from_site /\
    physical_path point fs dest /\ requests fs = requests es /\
    (exists before, requests before = requests prefix /\
      (owed i -> fit (environment i) -> u = turn (actual i) -> physical_path initial (before ++ fs) dest)) /\
    through_call i origin (table_reply i plan) (prefix ++ es) target /\ client_at i dest target /\
    NativeKernelLinear.builder_at L a ds limits G budget St /\ cache_link a L B m cq gq t /\
    fetch L (at_cell key) = Some (enc_typed w s v) /\ fetch L (at_cell f) = Some (norm_value v).

(* Preserve both argument reads without a separation requirement between
   them. Each argument must be external to the mutated Builder cell. *)
Lemma lookup_operand_width : forall i u sigma own h k K M n a arg ty ds limits G r St x w s
    (A : state) B m (op j : nat) cq gq t,
  let cmd := builder_value a arg ty k in let origin := (sigma,Running cmd K (State M n)) in
  client_at i (at_host i sigma own h cmd K) origin ->
  NativeKernelLinear.builder_at M a ds limits G r St ->
  fetch M arg = Some (enc_of_term x) -> root arg <> a -> NativeKernelTrees.term_fits x ->
  fetch M ty = Some (type_value w s) -> root ty <> a -> fits_width w ->
  cache_link a M B m cq gq t ->
  (exists policy events tau d result final,
    let target := (tau,ends k K (State M d) result) in
    let response := response_point (actual i) tau own final k K result 0 in
    n <= d /\ through_call i origin (table_reply i policy) events target /\
    client_at i response target /\ charged (actual i) result (requests events) /\
    (exists prefix suffix site point fs, events = prefix ++ suffix /\
       through_call i origin (table_reply i u) prefix site /\ client_at i point site /\
       physical_path point fs response /\ requests fs = requests suffix /\
       exists before, requests before = requests prefix /\
         (owed i -> fit (environment i) -> u = turn (actual i) ->
          physical_path (at_host i sigma own h cmd K) (before ++ fs) response)) /\
    (early_value result \/ (exists e, result = Thrown e) \/
       exists rs z full dc fresh,
         result = Normal (successful rs z) /\ natural_table T_terms full dc 0 fresh (map fst rs) /\
         rows fresh = enc_terms rs /\ rows_fit rs /\ fits_wide z /\
         NativeKernelLinearMembers.value_good ds limits G St x w s (enc_expression rs z) St)) \/
  operand_miss i u origin (at_host i sigma own h cmd K) own k K M n a arg ty ds limits G r St x w s B m cq gq t.
Proof.
  intros i u sigma own h k K M n a arg ty ds limits G r St x w s A B m op j cq gq t
    cmd origin At Builder Read Apart Fit TypeAt Other OK Linked.
  destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Builder) as [fields Obj].
  assert (Early : a < n) by exact (NativeCxxLogic.fetch_root _ _ _ _ Obj
    (NativeUnrTableBirth.running_below _ _ _ _ _ _ _ _ At)).
  destruct (value_lookup_width i u sigma own h k K M n a arg ty ds limits G r St x w s A B m op j cq gq t
    At Builder Read Apart Fit TypeAt Other OK Linked)
    as (N & pre & before & held & Took & Opened & Pre & Init & Before & Live & Cases).
  destruct r as [|budget].
  - destruct Cases as (es & fs & final & Walk & No & Free & Run & Seen & Later & Charge & End).
    left. eexists u,(pre ++ es),sigma,_,_,final.
    split; [exact Later|]. split; [exact Run|]. split; [exact Seen|]. split; [exact Charge|].
    split; [|exact (or_introl End)].
    eexists pre,es,_,_,fs. refine (conj eq_refl (conj Before (conj Live (conj Walk (conj (eq_trans Free (eq_sym No)) _))))).
    exists before. split; [now rewrite Pre,Init|intros; exact (physical_join _ _ _ _ _ Opened Walk)].
  - destruct Cases as (head & mid & f & prior & returned & _ & Prefix & LinkedAt & Physical & Later & _ &
        [(cost & d & result & es & fs & final & Walk & No & Free & Run & Seen & Time & Charge & End)|
         (v & _ & V & Norm & _ & Progress)]).
    all: assert (Price0 : requests (before ++ head) = requests (pre ++ head))
      by (unfold requests in *; now rewrite !flat_map_app,Init,Pre).
    + left. exists u,(pre ++ head ++ es),mid,d,result,final.
      rewrite app_assoc. split; [exact Time|]. split; [exact Run|]. split; [exact Seen|]. split; [exact Charge|].
      split; [|exact (or_introl End)].
      eexists (pre ++ head),es,_,_,fs.
      refine (conj eq_refl (conj Prefix (conj LinkedAt (conj Walk (conj (eq_trans Free (eq_sym No)) _))))).
      exists (before ++ head). split; [exact Price0|]. intros O F T. exact (physical_join _ _ _ _ _ (Physical O F T) Walk).
    + destruct Progress as (plan & tau & full & physical & res & g & d & answer & first & prefix &
        _ & _ & _ & Key & Finish & _ & Decision & Model &
        [(index & es & fs & last & _ & _ & Next & _ & Path & Price & Run & End & Current & Link & Value & Normal)|
         (result & Equal & Last & Success)]).
      * rewrite Next in Model. right. unfold operand_miss. eexists budget,N,f,v,d,plan,tau,_,fs,es,last,(pre ++ head),_.
        refine (conj eq_refl (conj Took (conj Later (conj (Nat.le_trans _ _ _ Key Finish)
          (conj V (conj Norm (conj Model (conj Prefix (conj LinkedAt (conj Path (conj Price (conj _ (conj Run (conj End (conj Current (conj Link (conj Value Normal))))))))))))))))).
        exists (before ++ head). split; [exact Price0|]. intros O F T. exact (physical_join _ _ _ _ _ (Physical O F T) Path).
      * destruct Last as (es & fs & final & _ & Walk & Price & Run & End & Charge).
        left. exists plan,((pre ++ head) ++ es),tau,d,result,final.
        split; [unfold key_cell,after in Key; destruct (owns_storage (enc_of_term v)); lia|].
        split; [exact Run|]. split; [exact End|]. split; [exact Charge|].
        split.
        { eexists (pre ++ head),es,_,_,fs. refine (conj eq_refl (conj Prefix (conj LinkedAt (conj Walk (conj Price _))))).
          exists (before ++ head). split; [exact Price0|]. intros O F T. exact (physical_join _ _ _ _ _ (Physical O F T) Walk). }
        destruct result as [out|e].
        -- right. right. rewrite Equal in Decision.
           destruct (operand_header i M N n a ds limits G budget St f w s v g B m
             (operation full) (asked full) t _ res d out Early Later Builder Took Decision)
             as (rs & z & copy & dc & fresh & -> & Table).
           exists rs,z,copy,dc,fresh. split; [reflexivity|].
           destruct Table as (Natural & Rows & Sizes & Wide).
           split; [exact Natural|]. split; [exact Rows|]. split; [exact Sizes|]. split; [exact Wide|].
           rewrite Equal in Model.
           destruct Model as (ys & k0 & e & Eq & Found & Same & FitRows & FitZ).
           assert (Expr : enc_expression rs z = enc_expression ys k0).
           { exact (f_equal (fun r => match r with RVal (VExp _ _ _ a) => a | _ => VUnit end) Eq). }
           split.
           { pose proof (NativeKernelLinearConstraints.builder_state_fits _ _ _ _ _ _ _ Builder) as SF.
             apply SF in Found. exact Found. }
           exists ys,k0,e. split; [exact Expr|]. split; [exact Same|].
           split; [exact FitRows|]. split; [exact FitZ|].
           exists 1. intros [|l] Depth; [lia|]. apply LinearConsistency.value_recorded.
           rewrite <- Norm. exact Found.
        -- right. left. exists e. reflexivity.
Qed.

Corollary lookup_operand : forall i u sigma own h k K M n a arg ty ds limits G r St x w s
    (A : state) B m (op j : nat) cq gq t,
  let cmd := builder_value a arg ty k in let origin := (sigma,Running cmd K (State M n)) in
  client_at i (at_host i sigma own h cmd K) origin ->
  NativeKernelLinear.builder_at M a ds limits G r St ->
  fetch M arg = Some (enc_of_term x) -> root arg <> a -> NativeKernelTrees.term_fits x ->
  fetch M ty = Some (type_value w s) -> root ty <> a -> Syntax.int_ty_ok w s = true ->
  cache_link a M B m cq gq t ->
  (exists policy events tau d result final,
    let target := (tau,ends k K (State M d) result) in
    let response := response_point (actual i) tau own final k K result 0 in
    n <= d /\ through_call i origin (table_reply i policy) events target /\
    client_at i response target /\ charged (actual i) result (requests events) /\
    (exists prefix suffix site point fs, events = prefix ++ suffix /\
       through_call i origin (table_reply i u) prefix site /\ client_at i point site /\
       physical_path point fs response /\ requests fs = requests suffix /\
       exists before, requests before = requests prefix /\
         (owed i -> fit (environment i) -> u = turn (actual i) ->
          physical_path (at_host i sigma own h cmd K) (before ++ fs) response)) /\
    (early_value result \/ (exists e, result = Thrown e) \/
       exists rs z full dc fresh,
         result = Normal (successful rs z) /\ natural_table T_terms full dc 0 fresh (map fst rs) /\
         rows fresh = enc_terms rs /\ rows_fit rs /\ fits_wide z)) \/
  operand_miss i u origin (at_host i sigma own h cmd K) own k K M n a arg ty ds limits G r St x w s B m cq gq t.
Proof.
  intros i u sigma own h k K M n a arg ty ds limits G r St x w s A B m op j cq gq t
    cmd origin At Builder Read Apart Fit TypeAt Other OK Linked.
  destruct (lookup_operand_width i u sigma own h k K M n a arg ty ds limits G r St x w s
    A B m op j cq gq t At Builder Read Apart Fit TypeAt Other
    (NativeKernelLinearValues.int_ty_ok_width w s OK) Linked)
    as [(policy & events & tau & d & result & final & Later & Run & End & Price & Path & Answer)|Miss].
  2: { now right. }
  left. exists policy,events,tau,d,result,final.
  split; [exact Later|]. split; [exact Run|]. split; [exact End|]. split; [exact Price|]. split; [exact Path|].
  destruct Answer as [Early|[Raised|(rs & z & full & dc & fresh & Eq & Table & Rows & Sizes & Wide & _)]].
  - now left.
  - now right; left.
  - right;right. exists rs,z,full,dc,fresh. exact (conj Eq (conj Table (conj Rows (conj Sizes Wide)))).
Qed.


Corollary product_operand : forall i u sigma own h k K M n a p cl idx ds limits G r St x w s
    (A : state) B m (op j : nat) cq gq t,
  let arg := value_argument p cl idx in let ty := member p F_type in
  let cmd := value_call (at_cell a) p cl idx k in let origin := (sigma,Running cmd K (State M n)) in
  client_at i (at_host i sigma own h cmd K) origin ->
  NativeKernelLinear.builder_at M a ds limits G r St ->
  fetch M arg = Some (enc_of_term x) -> root p <> a -> NativeKernelTrees.term_fits x ->
  fetch M ty = Some (type_value w s) -> Syntax.int_ty_ok w s = true ->
  cache_link a M B m cq gq t ->
  (exists policy events tau d result final,
    let target := (tau,ends k K (State M d) result) in
    let response := response_point (actual i) tau own final k K result 0 in
    n <= d /\ through_call i origin (table_reply i policy) events target /\
    client_at i response target /\ charged (actual i) result (requests events) /\
    (exists prefix suffix site point fs, events = prefix ++ suffix /\
       through_call i origin (table_reply i u) prefix site /\ client_at i point site /\
       physical_path point fs response /\ requests fs = requests suffix /\
       exists before, requests before = requests prefix /\
         (owed i -> fit (environment i) -> u = turn (actual i) ->
          physical_path (at_host i sigma own h cmd K) (before ++ fs) response)) /\
    (early_value result \/ (exists e, result = Thrown e) \/
       exists rs z full dc fresh,
         result = Normal (successful rs z) /\ natural_table T_terms full dc 0 fresh (map fst rs) /\
         rows fresh = enc_terms rs /\ rows_fit rs /\ fits_wide z)) \/
  operand_miss i u origin (at_host i sigma own h cmd K) own k K M n a arg ty ds limits G r St x w s B m cq gq t.
Proof.
  intros i u sigma own h k K M n a p cl idx ds limits G r St x w s A B m op j cq gq t
    arg ty cmd origin At Builder Read Apart Fit TypeAt OK Linked.
  exact (lookup_operand i u sigma own h k K M n a arg ty ds limits G r St x w s A B m op j cq gq t
    At Builder Read Apart Fit TypeAt Apart OK Linked).
Qed.
