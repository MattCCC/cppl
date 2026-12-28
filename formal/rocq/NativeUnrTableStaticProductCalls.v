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
From CppL Require NativeUnrTableBirth Normalize NativeUnrTableBuildPrefixExit.
From CppL Require Import NativeUnrTableSubtractResult NativeUnrTablePathRepeat.
From CppL Require Import NativeUnrTableStaticProductLookup NativeUnrTableStaticProductFailure.
Import BodySteps.
Local Opaque NativeUnrMarks.table_here NativeUnrMarks.declared_class NativeUnrMarks.table_entry
  NativeUnrMarks.given_here NativeUnrMarks.iterator_here NativeCxxInteger.convert.
Local Opaque static_math static_found static_body narrowed_start bounds_command.

Definition waiting_product i u origin own K M n a p k ds limits G r St x y w s B m cq gq t :=
  exists phase cl policy pre tau d held,
    let idx := match phase with LeftValue => 0 | RightValue _ _ _ => 1 end in
    let arg := value_argument p cl idx in let ty := member p F_type in
    let term := match phase with LeftValue => x | RightValue _ _ _ => y end in
    let F := value_frames phase k K in let N := value_locals phase M in
    let after_value := product_callback phase a p in
    let cmd := value_call (at_cell a) p cl idx after_value in
    let entry := (tau,Running cmd F (State N d)) in
    through_call i origin (table_reply i policy) pre entry /\
    client_at i (at_host i tau own held cmd F) entry /\
    operand_miss i u entry (at_host i tau own held cmd F) own after_value F N d a arg ty ds limits G r St term w s B m cq gq t /\
    match phase with
    | LeftValue => d = S n
    | RightValue l lhs z => n < l /\ d = S (S l) /\
        exists full dc fresh, natural_table T_terms full dc 0 fresh (map fst lhs) /\
          rows fresh = enc_terms lhs /\ rows_fit lhs /\ fits_wide z
    end.

Definition product_finished i origin own K M n k :=
  exists policy es tau f result final,
    let target := (tau,ends k K (State M f) result) in
    let finish := response_point (actual i) tau own final k K result 0 in
    n <= f /\ through_call i origin (table_reply i policy) es target /\
    client_at i finish target /\ charged (actual i) result (requests es) /\
    ((exists e, result = Thrown e) \/
     (exists v, core_error v /\ result = Normal (RVal (VExp (RInt KBool) (RClass C_CoreError) false v))) \/
     exists b, result = Normal (product_answer b)).

Theorem product_calls : forall i u sigma own h k K M n a p o ds limits G r St x y w s
    (A : state) B m (op j : nat) cq gq t D q dc dg tree,
  let cmd := product_start a p k in let origin := (sigma,Running cmd K (State M n)) in
  client_at i (at_host i sigma own h cmd K) origin ->
  NativeKernelLinear.builder_at M a ds limits G r St ->
  fetch M p = Some (NativeKernelLinear.enc_prim o w s [x;y]) -> root p <> a ->
  NativeKernelTrees.term_fits x -> NativeKernelTrees.term_fits y -> Syntax.int_ty_ok w s = true ->
  cache_link a M B m cq gq t -> range_link a M D q dc dg tree ->
  product_finished i origin own K M n k \/
  (o = Syntax.MulFits /\ waiting_product i u origin own K M n a p k ds limits G r St x y w s B m cq gq t) \/
  (exists policy history tau l left z d right z' f b lo hi fs es final saved,
    let from := receive_rhs a p l (successful right z') in
    let F := result_stack l k K in let N := held_sub l left z M in
    let before := (tau,Running from F (State N d)) in
    let dest := check_ranges a p l d f b in let J := Automatic b::Automatic f::Automatic d::F in
    let T := range_heap (held_sub d right z' N) f b lo hi in let target := (tau,Running dest J (State T (S b))) in
    o = Syntax.MulFits /\ n < l /\ l < d /\ S (S (S d)) <= f /\ S (S (S f)) <= b /\
    fits_range lo /\ fits_range hi /\
    through_call i origin (table_reply i policy) history before /\
    client_at i (at_host i tau own saved from F) before /\
    physical_path (at_host i tau own saved from F) fs (at_host i tau own final dest J) /\
    requests fs = [] /\ requests es = [] /\
    through_call i origin (table_reply i policy) (history ++ es) target /\
    client_at i (at_host i tau own final dest J) target).
Proof.
  intros i u sigma own h k K M n a p o ds limits G r St x y w s A B m op j cq gq t D q dc dg tree
    cmd origin At Builder Prim Apart X Y Width Cache Link.
  pose proof (NativeUnrTableBirth.running_below _ _ _ _ _ _ _ _ At) as Low.
  destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Builder) as [fields Obj].
  destruct (Syntax.op_eqb o Syntax.MulFits) eqn:Test.
  2: { assert (Other : o <> Syntax.MulFits) by (intros ->; discriminate Test).
       destruct (reads_client i u sigma own _ _ _ _ _ _
         (product_skip (actual i) M n a p o w s [x;y] k K Other Prim) h At)
         as (es & fs & final & Walk & No & Free & Trace & End).
       left. exists u,es,sigma,n,(Normal (product_answer false)),final.
       split; [lia|]. split; [exact Trace|]. split; [exact End|].
       split; [intros ? Bad; discriminate|]. right. right. now exists false. }
  assert (Op : o = Syntax.MulFits) by (destruct o; discriminate || reflexivity). subst o.
  pose proof Prim as Seen. unfold fetch in Seen.
  destruct (lookup (root p) M) as [cl|] eqn:Read; [|discriminate].
  destruct (current p cl) eqn:Live; [|discriminate].
  destruct (primitive_parts _ _ _ _ _ _ _ Prim) as [Ty Args].
  assert (First : fetch M (value_argument p cl 0) = Some (enc_of_term x))
    by (eapply NativeCxxLogic.fetch_extend; [exact Read|exact Args|reflexivity]).
  assert (Second : fetch M (value_argument p cl 1) = Some (enc_of_term y))
    by (eapply NativeCxxLogic.fetch_extend; [exact Read|exact Args|reflexivity]).
  destruct (reads_client i u sigma own _ _ _ _ _ _
    (first_operand_call (actual i) M n a p _ cl w s x y k K Read Live Obj Prim) h At)
    as (pre & init & held & Walk & No & Free & Head & Ready).
  destruct (product_operand i u sigma own held (receive_lhs a p) (Caller k::K) M (S n) a p cl 0
    ds limits G r St x w s A B m op j cq gq t Ready Builder First Apart X Ty Width Cache)
    as [(plan & es & tau & l & v & got & Later & Run & Back & Paid & Body & Cases)|Missing].
  2: { right. left. split; [reflexivity|]. exists LeftValue,cl,u,pre,sigma,(S n),held.
       exact (conj Head (conj Ready (conj Missing eq_refl))). }
  pose proof (join_same _ _ _ _ _ _ _ _ Head Run ltac:(destruct v; intros [Bad|Bad]; discriminate)) as Whole.
  apply or_assoc in Cases. destruct Cases as [Err|(left & z & full & slot & fresh & -> & Table & Rows & Fit & Z)].
  - destruct (product_failed i _ tau own k K M a p LeftValue l v got origin _ Err Whole Back
      (paid_tail _ _ _ _ _ Paid)) as (tail & events & final & c & result & Path & Price & Done & Seen' & Charged & Time & Outcome).
    left. eexists _,_,tau,c,result,final. split; [lia|]. split; [exact Done|]. split; [exact Seen'|].
    split; [exact Charged|]. destruct Outcome as [Thrown0|Refused]; [left|right; left]; assumption.
  - assert (Under : NativeCxxLogic.below l M) by (eapply NativeCxxLogic.below_later; [exact Low|lia]).
    destruct (reads_client i u tau own _ _ _ _ _ _
      (second_operand_call (actual i) M l a p _ cl w s x y (Caller k::K) left z Under Read Live Obj Prim) got Back)
      as (next & steps & following & Path & None1 & None2 & Again & Start).
    pose proof (join_same _ _ _ _ _ _ _ _ Whole Again ltac:(intros [Bad|Bad]; discriminate)) as Both.
    set (N := held_sub l left z M).
    assert (Ext : NativeCxxLogic.extends M N) by (unfold N,held_sub;
      eapply NativeCxxLogic.extends_cons; [apply NativeCxxLogic.extends_refl|exact Low|lia]).
    pose proof (NativeKernelLinearConstraints.builder_at_extends _ _ _ _ _ _ _ _ Builder Ext) as Lift.
    assert (Held : cache_link a N B m cq gq t).
    { destruct Cache as (Stored & Bound & rs & Same & Field). split; [exact Stored|]. split; [exact Bound|].
      exists rs. split; [exact Same|]. eapply NativeCxxLogic.fetch_extends; eassumption. }
    destruct (product_operand i u tau own following (receive_rhs a p l) (result_stack l k K) N (S (S l))
      a p cl 1 ds limits G r St y w s A B m op j cq gq t Start Lift
      (NativeCxxLogic.fetch_extends _ _ _ _ Second Ext) Apart Y (NativeCxxLogic.fetch_extends _ _ _ _ Ty Ext)
      Width Held)
      as [(plan2 & es2 & tau2 & d & reply & saved & Later' & Run' & Back' & Paid' & Body' & Cases')|Miss].
    2: { right. left. split; [reflexivity|].
         eexists (RightValue l left z),cl,_,_,tau,(S (S l)),following.
         split; [exact Both|]. split; [exact Start|]. split; [exact Miss|].
         split; [lia|]. split; [reflexivity|]. exists full,slot,fresh. exact (conj Table (conj Rows (conj Fit Z))). }
    pose proof (join_same _ _ _ _ _ _ _ _ Both Run' ltac:(destruct reply; intros [Bad|Bad]; discriminate)) as Returned.
    apply or_assoc in Cases'. destruct Cases' as [Err|(right & z' & other & pos & second & -> & Table' & Rows' & Fit' & Z')].
    + destruct (product_failed i _ tau2 own k K M a p (RightValue l left z) d reply saved origin _
        Err Returned Back' (paid_tail _ _ _ _ _ Paid'))
        as (tail & events & final & c & result & Route & Price & Done & Seen' & Charged & Time & Outcome).
      left. eexists _,_,tau2,c,result,final. split; [lia|]. split; [exact Done|]. split; [exact Seen'|].
      split; [exact Charged|]. destruct Outcome as [Thrown0|Refused]; [left|right; left]; assumption.
    + let choices := lazymatch type of Returned with through_call _ _ (table_reply _ ?pi) _ _ => pi end in
      destruct (product_ranges i choices tau2 own A D q op j dc dg tree M a p l d left z right z' ds limits G r St
        (result_stack l k K) full slot 0 fresh other pos 0 second Builder Link Under ltac:(lia)
        Table Rows Fit Z Table' Rows' Fit' Z') as (f & b & lo & hi & Early & Late & Lo & Hi & Range).
      destruct (Range saved Back') as (last & events & final & Physical & None3 & None4 & Segment & J).
      right. right. eexists _,_,tau2,l,left,z,d,right,z',f,b,lo,hi,events,last,final,saved.
      split; [reflexivity|]. split; [lia|]. split; [lia|]. split; [exact Early|]. split; [exact Late|].
      split; [exact Lo|]. split; [exact Hi|]. split; [exact Returned|]. split; [exact Back'|].
      split; [exact Physical|]. split; [exact None4|]. split; [exact None3|]. split; [|exact J].
      apply keep_course; [|intros [Bad|Bad]; discriminate]. eapply course_app;
        [exact (proj1 Returned)|exact (proj1 Segment)].
Qed.
