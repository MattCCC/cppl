(* Natural insertion for the local expression uses its actual source
   operand. Compare the stopped bodies before resuming the caller. *)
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
From CppL Require Linear Syntax NativeCxxLogic NativeCxxHeapLogic NativeKernelLinear NativeKernelTrees NativeKernelValues
  NativeUnrBufferEndpoint NativeUnrBufferHost NativeUnrBufferEvidence NativeKernelLinearRanges
  NativeUnrBufferJoin NativeUnrBufferAgreement NativeUnrBufferSteps NativeUnrBufferSource NativeUnrBufferClient
  NativeCxxOperands NativeUnrMarks NativeUnrRun NativeUnrRunWithin NativeUnrSource NativeUnrTableDispatch
  NativeUnrTableInsert NativeUnrTableStack NativeUnrTableStable NativeKernelLinearValues NativeUnrOpaque
  NativeCxxInteger NativeCxxMaps NativeUnrTableBound NativeKernelSubtractDiagnostic.
From CppL Require Import NativeUnrTablePathStep NativeUnrTablePathRecurse NativeUnrTablePathFind
  NativeUnrTablePathMove NativeUnrTablePathEmplace NativeUnrTablePathWrite NativeUnrTablePathRepeat.
From CppL Require NativeKernelLinearConstraints NativeKernelLinearMembers NativeKernelLinearFactors
  NativeCxxOrderBridge NativeKernelCheckRefinement Normalize.
From CppL Require Import NativeUnrTablePathBorrow NativeUnrTablePathCoverage NativeUnrTablePathState.
From CppL Require Import NativeUnrTablePathProduct NativeUnrTableRegistrationReads NativeUnrTableRegistrationRange.
From CppL Require NativeUnrTablePathValue NativeKernelLinearVariable NativeKernelLinearLevels NativeKernelLinearSteps
  NativeKernelLinearValueModel NativeKernelLinearConversion.
From CppL Require NativeUnrTableNaturalInsert NativeUnrTableQueries NativeUnrTableIterators
  NativeUnrTableSubtractBridge NativeKernelSourceDispatch.
From CppL Require Import NativeUnrTableRangeSteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation source i pi := (course drawing reply event count (stepping i) pi).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.

Lemma stopped_table : forall i base sigma id args s bill u r es v a,
  @table_path_in Coefficients (actual i) id args s bill u r ->
  source i (table_reply i base) (sigma,Running (NativeUnrRun.kernel_enter id args) [] s)
    es (sigma,Stopped (NativeUnrTableStack.returned v a)) ->
  v = u /\ a = r /\ requests es = bill.
Proof.
  intros * Run Body.
  destruct (Run Return [] base) as (events & Steps & Price).
  pose proof (ordinary_trace _ _ _ _ Steps) as Done.
  rewrite <- (reply_table i base) in Done.
  pose proof (NativeUnrTableStack.invoke_body _ _ _ _ _ _ _ _ _ Done) as Lead.
  destruct (leads_course _ _ _ _ _ Lead sigma) as (fs & tau & Text & Charge).
  destruct (same_body _ _ _ _ _ Body ltac:(intros; reflexivity) _ _ Text
    ltac:(intros; reflexivity)) as [-> Eq].
  assert (Same : v = u /\ a = r).
  { destruct r,a; cbn [NativeUnrTableStack.returned] in Eq; split; congruence. }
  split; [exact (proj1 Same)|]. split; [exact (proj2 Same)|].
  change (requests fs = requests events) in Charge. now rewrite Charge.
Qed.

Definition term_store f M :=
  let n := S (S f) in
  let H := memory (tick (born (enc_expression [] 0) (State M f))) in
  HStore (State [] n) (State H n) (blocks (placed (table_object Leaf) (header_storage n))) 0 0.

Local Abbreviation starting f M := (tick (born (enc_expression [] 0) (State M f))).
Local Abbreviation term_need := ([Row (RInt (KU 32)) (RInt (KI 128))]).

Definition term_delivery i base sigma own entry M f K index ix k u r es saved physical full answer :=
  let call := single_call f index k in
  let start := (sigma,Running call K (starting f M)) in
  let target := (sigma,ends (fun _ => k) K u r) in
  let here := at_host i sigma own entry call K in
  let ready := response_point (actual i) sigma own saved (fun _ => k) K r 0 in
  let stored := term_store f M in
  let before := Site (terms f) 0 (autos stored) (blocks stored) 0 0 in
  let after := Site (terms f) 0 (autos stored) (blocks full) (operation full) (asked full) in
  let denial := serve (actual i) (S (S f)) 0 term_need in
  requests es = [(S (S f),0,term_need)] /\
  through_call i start (table_reply i base) es target /\ client_at i ready target /\
  walk segment event segment_step (AtSite before here) physical (AtClient after ready) /\
  Forall defined physical /\ requests physical = requests es /\
  truns (actual i) kernel_special (literal_site stored M f index) physical
    [Acquired (S (S f)) term_need denial] (table_end full answer) /\
  client full = State [] (next u) /\ memory (autos full) = memory (starting f M) /\
  match denial with
  | Some err => answer = Thrown err /\ blocks full = blocks stored
  | None =>
      answer = Normal (made_answer 1) /\ next (blocks full) = 2 /\
      exists t, natural_table T_terms full 0 0 t [ix] /\
        rows t = [(V_index ix,V_wide 1)] /\ cells t = [1]
  end.

Lemma closed_term : forall E x es ns h r,
  truns E kernel_special x es ns (lands TReturn [] h r) ->
  truns E kernel_special x (es ++ [exit_event r]) ns (table_end h r).
Proof.
  intros * Run. rewrite <- app_nil_r with (l := ns).
  eapply truns_trans; [exact Run|]. destruct r;
    refine (TNext _ _ _ _ _ [] _ _ _ _); [reflexivity|constructor|reflexivity|constructor].
Qed.

Theorem singleton_member : forall i base sigma own entry M f K index ix k,
  let c := single_call f index k in
  let src := (sigma,Running c K (starting f M)) in
  NativeCxxLogic.below f M -> fetch M index = Some (V_index ix) -> fits_index ix ->
  client_at i (at_host i sigma own entry c K) src ->
  let '(u,r) := single_result i M f ix in
  exists es saved physical full answer,
    term_delivery i base sigma own entry M f K index ix k u r es saved physical full answer.
Proof.
  intros * Low Ix Fit Client.
  set (n := S (S f)). set (U := starting f M).
  set (B := blocks (placed (table_object Leaf) (header_storage n))).
  set (H := memory U). set (stored := term_store f M).
  assert (Natural : natural_table T_terms stored 0 0 Leaf []).
  { destruct (divisions_header (header_storage n) (NativeCxxLogic.below_nil 0)) as [Table Bound].
    split; [reflexivity|]. split; [reflexivity|]. split; [exact Table|].
    split; [|exact Bound]. split; [reflexivity|]. split; constructor. }
  assert (Map : map_at T_terms (rows Leaf) 0 (State H n) (terms f)).
  { exists (enc_expression [] 0). split; [exact (NativeCxxHeapLogic.lookup_cons_eq _ _ _)|].
    split; [now left|reflexivity]. }
  assert (Own : own_object (terms f)).
  { split; [reflexivity|]. constructor; [eexists; reflexivity|constructor]. }
  assert (Key : fetch H index = Some (V_index ix)).
  { unfold H,U. cbn [tick born memory next]. rewrite NativeCxxLogic.fetch_there; [exact Ix|].
    exact (Nat.lt_neq _ _ (NativeCxxLogic.fetch_root _ _ _ _ Ix Low)). }
  assert (Wide : fits_wide 1) by (unfold fits_wide; lia).
  destruct (NativeUnrTableNaturalInsert.insert_segment i base (autos stored) T_terms sigma own entry
    (fun _ => k) K H n (memory B) (next B) 0 0 0 0 Leaf [] 0 (terms f) index ix 137
    [RVal (V_wide 1)] (V_wide 1) (V_wide 1) Natural Map Own Key Fit
    (NativeUnrTableNaturalInsert.EmplaceValue T_terms H _ (simple_wide _ Wide))
    (wide_coerces _ Wide) Client)
    as (full & answer & es & physical & ns & saved & N & d & r & t & keys & version &
       Walk & Safe & Price & Equal & Autos & Later & Op & Part & Clock & Time & Charged &
       Through & Back & Tbl & Next & Written & Body & Put & tail & Trace & Text).
  destruct (fresh_coefficient (actual i) [] H n B 0 ix 1 ns full answer Put)
    as (Charge & ClientClock & Held & Result).
  rewrite Charge in Body. pose proof (closed_term _ _ _ _ _ _ Body) as Exit.
  pose proof (coefficient_passage (actual i) U f index ix (RVal (V_wide 1)) 1
    (NativeCxxHeapLogic.lookup_cons_eq _ _ _) Key Fit (or_introl eq_refl) Wide) as Source.
  unfold coefficient_result in Source.
  change (next U) with n in Source. change (memory U) with H in Source.
  unfold single_result. change (S (S f)) with n.
  change [Row (i_key T_terms) (i_value T_terms)] with term_need.
  destruct (serve (actual i) n 0 term_need) as [err|] eqn:Serve.
  2: unfold H,U in Source; cbn [memory tick born] in Source;
       rewrite NativeUnrTableTree.update_cons_eq in Source.
  all: destruct (stopped_table _ _ _ _ _ _ _ _ _ _ _ _ Source Text) as (Eq & -> & Paid);
    injection Eq as -> ->.
  all: exists es,(at_clock saved (S n)),(physical ++ [exit_event answer]),full,answer.
  all: unfold term_delivery; cbv zeta; fold n; rewrite Serve;
    split; [rewrite Trace; exact Paid|]; split; [exact Through|]; split; [exact Back|];
    split; [exact Walk|]; split; [exact Safe|]; split; [exact (eq_sym Price)|];
    exact (conj Exit (conj ClientClock (conj Held Result))).
Qed.

Local Abbreviation pending_client i sigma own h x :=
  ((actual i,(sigma,replay own h x)) : NativeUnrBufferEndpoint.point).
Local Abbreviation suspended_call := NativeUnrTableStack.suspend.
Local Abbreviation call_outcome := NativeUnrTableStack.returned.
Local Abbreviation coefficient_trace := (@client_trace_in Coefficients).

(* Only complete calls are cut out of the source execution. Comparing
   at Stopped avoids an injectivity assumption on the continuation. *)
Lemma split_client : forall E x es y, coefficient_trace E x es y ->
  forall fs o, coefficient_trace E x fs (Stopped o) ->
  exists rest, fs = es ++ rest /\ coefficient_trace E y rest (Stopped o).
Proof.
  intros * Prefix. induction Prefix as [x|x e y es z Plain Step Run IH].
  - intros. exists fs. now split.
  - intros fs o Whole. inversion Whole as [|? f u tail ? Free Move Next]; subst.
    + contradiction.
    + specialize (Step 0). rewrite (Move 0) in Step. injection Step as <- <-.
      destruct (IH _ _ Next) as (rest & -> & Done). exists rest. now split.
Qed.

Lemma trace_client : forall i sigma own h x es y,
  client_trace (actual i) x es y -> live_client y ->
  client_at i (pending_client i sigma own h x) (sigma,x) ->
  exists saved,
    walk NativeUnrBufferEndpoint.point event non_table_step
      (pending_client i sigma own h x) es (pending_client i sigma own saved y) /\
    keeps_hidden own h saved /\ client_at i (pending_client i sigma own saved y) (sigma,y).
Proof.
  intros * Run Live ((_ & Seen) & (G & Lead & Accounts & Tags) & _).
  pose proof (trace_alive _ _ _ _ Run Live) as Alive.
  change (NativeUnrBufferHost.sees (actual i) (NativeUnrHost.entered NativeKernelSourceDispatch.captured)
    (NativeUnrBufferSource.kernel_buffer (actual i)) NativeUnrBufferJoin.join
    (NativeUnrBufferJoin.member (actual i)) (replay own h x) x) in Seen.
  assert (Held : NativeUnrBufferHost.held (replay own h x) = own)
    by (destruct x; [reflexivity|reflexivity|contradiction]).
  cbn [snd] in Accounts,Tags. rewrite Held in Accounts,Tags.
  assert (Earlier : forall a, own a = true -> a < clock_of x).
  { destruct x;cbn [replay] in Seen;try contradiction;inversion Seen;subst;
      match goal with T : NativeUnrBufferHost.tidy _ _ _ |- _ => exact (proj2 T) end. }
  destruct (replayed _ _ _ _ Run Live sigma own h Seen Tags)
    as (saved & Walk & Hidden & Visible & Marked).
  replace (actual i) with (NativeCxxOrderBridge.turning (actual i) (turn (actual i))) in Run
    by (generalize (actual i); intros []; reflexivity).
  destruct (trace_grants i _ _ _ _ Run Live own G sigma Lead Accounts Tags Earlier)
    as (J & Reached & Charged).
  exists saved. split; [exact Walk|]. split;[exact Hidden|].
  destruct y;try contradiction;refine (conj (conj eq_refl Visible) (conj _ I));
    exists J;exact (conj Reached (conj Charged Marked)).
Qed.

(* A range access consults the receiver of the source iterator.  The
   table header and its single row are in distinct slots. *)
Definition one_tree x y := Branch Leaf 1 x y 1 Leaf.
Definition one_storage x y := [(1,Cell 0 (node x y Leaf Leaf None 1));
  (0,Cell 0 (table_object (one_tree x y)))].

Lemma one_layout : forall x y,
  NativeCxxLogic.below 2 (one_storage x y) /\ table_in (one_storage x y) 0 0 (one_tree x y).
Proof.
  intros. split.
  - apply NativeCxxLogic.below_cons; [apply NativeCxxLogic.below_cons;[apply NativeCxxLogic.below_nil|lia]|lia].
  - split;[reflexivity|]. split.
    + split;[exists 0; reflexivity|now split].
    + split; [repeat constructor; simpl; intuition discriminate|].
      split; [repeat split|]. cbn. repeat split; lia.
Qed.

Definition term_call i sigma own h k K s j args :=
  exists price t r events final,
    let start := at_host i sigma own h (Invoke j args k) K in
    let finish := response_point (actual i) sigma own final k K r 0 in
    @table_path_in Coefficients (actual i) j args s price t r /\
    physical_path start events finish /\ requests events = price /\
    keeps_hidden own h final /\ client_at i finish (sigma,ends k K t r).

Lemma insert_term_call : forall i sigma own h k K M c f index ix arg z,
  lookup f M = Some (Cell 0 (enc_expression [] 0)) ->
  fetch M index = Some (V_index ix) -> fits_index ix ->
  coefficient_argument M arg z -> fits_wide z ->
  let args := [RLoc (terms f);RLoc index;arg] in
  client_at i (at_host i sigma own h (Invoke 137 args k) K)
    (sigma,Running (Invoke 137 args k) K (State M c)) ->
  term_call i sigma own h k K (State M c) 137 args.
Proof.
  intros * Old Key Fit Arg Wide args At.
  set (B := blocks (placed (table_object Leaf) (header_storage c))).
  set (stored := HStore (State [] c) (State M c) B 0 0).
  assert (Natural : natural_table T_terms stored 0 0 Leaf []).
  { destruct (divisions_header (header_storage c) (NativeCxxLogic.below_nil 0)) as [Table Bound].
    split; [reflexivity|]. split; [reflexivity|]. split; [exact Table|].
    split; [|exact Bound]. split; [reflexivity|]. split; constructor. }
  assert (Map : map_at T_terms (rows Leaf) 0 (State M c) (terms f)).
  { exists (enc_expression [] 0). exact (conj Old (conj (or_introl eq_refl) eq_refl)). }
  assert (Own : own_object (terms f)).
  { split; [reflexivity|]. constructor; [eexists; reflexivity|constructor]. }
  assert (Arguments : NativeUnrTableNaturalInsert.insert_arguments T_terms M 137 [arg] (V_wide z) (V_wide z)).
  { destruct Arg as [->|(p & -> & Get)].
    - exact (NativeUnrTableNaturalInsert.EmplaceValue T_terms M _ (simple_wide _ Wide)).
    - exact (NativeUnrTableNaturalInsert.EmplaceLocal T_terms M _ _ Get (simple_wide _ Wide)). }
  destruct (NativeUnrTableNaturalInsert.insert_segment i (turn (actual i)) (autos stored) T_terms
    sigma own h k K M c (memory B) (next B) 0 0 0 0 Leaf [] 0 (terms f) index ix 137
    [arg] (V_wide z) (V_wide z) Natural Map Own Key Fit Arguments (wide_coerces _ Wide) At)
    as (full & answer & es & physical & ns & saved & N & d & r & t & keys & version &
       Walk & Safe & Price & Equal & Autos & Later & Op & Part & Clock & Time & Charged &
       Through & Back & Tbl & Next & Written & Body & Put & tail & Trace & Text).
  assert (Keep : keeps_hidden own h saved).
  { unfold NativeUnrTableSubtractBridge.row_saved in Written.
    destruct (version =? 0) as [|] eqn:Test.
    - rewrite (proj1 Written). apply kept_here.
    - destruct (entering _ _ _ _ _ _ _ _ _ _ At) as (_ & _ & Tags & _).
      pose proof (reads_value _ _ _ _ Tags (NativeCxxHeapLogic.fetch_cell _ _ _ _ Old)
          ltac:(intros; discriminate)) as Plain.
      change (own f && true = false) in Plain. rewrite Bool.andb_true_r in Plain.
      exact (plain_keeps _ _ _ _ _ _ Plain (proj1 Written)). }
  pose proof (coefficient_passage (actual i) (State M c) f index ix arg z Old Key Fit Arg Wide) as Source.
  destruct (coefficient_result (actual i) (State M c) f ix z) as [u a].
  destruct (stopped_table _ _ _ _ _ _ _ _ _ _ _ _ Source Text) as (<- & <- & Paid).
  exists [(c,0,[Row (RInt (KU 32)) (RInt (KI 128))])],(State N d),r,
    (physical ++ [exit_event answer]),(at_clock saved d).
  split;[exact Source|]. split;[exact (physical_member _ _ _ _ _ Walk)|].
  split;[rewrite <- Price,Trace;exact Paid|]. split;[|exact Back].
  eapply kept_next;[exact Keep|]. repeat split. exists []. reflexivity.
Qed.

Lemma coefficient_member : forall i sigma own h k K s j args,
  coefficient_call j args s ->
  client_at i (at_host i sigma own h (Invoke j args k) K) (sigma,Running (Invoke j args k) K s) ->
  term_call i sigma own h k K s j args.
Proof.
  intros * Call At. destruct Call as [[M c] p g x y j Id Map|[M c] p g x y j Id Map|
    [M c] f index ix arg z Old Key Fit Arg Wide].
  3: exact (insert_term_call _ _ _ _ _ _ _ _ _ _ _ _ _ Old Key Fit Arg Wide At).
  all: destruct (one_layout x y) as [Low Table];
    pose proof (caller_clock _ _ _ _ _ _ _ _ At) as Same;
    destruct (range_passage_in Coefficients (actual i) _ _ _ _ Map
      (or_intror (conj eq_refl (ex_intro _ _ (ex_intro _ _ eq_refl))))) as (Begin & End & Row & Advance).
  - destruct (NativeUnrTableQueries.query_segment i (turn (actual i)) sigma T_terms [(x,y)] g p M c
      j (one_tree x y) 0 0 (autos h) (one_storage x y) 2 0 0 k K own h
      (or_intror Id) eq_refl Map Table At) as (fs & es & Walk & Safe & No & _ & _ & Back).
    rewrite Same in Walk,Back.
    exists [],(State M c),(Normal (NativeUnrTableQueries.query_result j (one_tree x y) g p)),fs,h.
    split; [destruct Id as [->| ->]; [exact Begin|exact End]|].
    split; [exact (physical_member _ _ _ _ _ Walk)|]. exact (conj No (conj (kept_here _ _) Back)).
  - assert (Id' : j = 123%positive \/ j = 124%positive \/ j = 125%positive)
      by (destruct Id as [->| ->]; [now left|right;now right]).
    assert (Arg : NativeUnrTableIterators.iterator_arg j p (stamped g p) 0 =
                    RVal (VIter (stamped g p) 0)) by (destruct Id as [->| ->]; reflexivity).
    rewrite <- Arg in At |- *.
    destruct (NativeUnrTableIterators.iterator_segment i (turn (actual i)) sigma T_terms [(x,y)] g p M c
      j (one_tree x y) 0 0 (autos h) (one_storage x y) 2 0 0 k K own h p 0 1
      Id' eq_refl Map Low Table eq_refl ltac:(destruct Id as [->| ->]; discriminate) At)
      as (fs & es & Walk & Safe & No & _ & _ & Back).
    rewrite Same in Walk,Back.
    exists [],(State M c),(Normal (NativeUnrTableIterators.iterator_reply j (stamped g p) 0)),fs,h.
    split; [destruct Id as [->| ->]; [exact Row|exact Advance]|].
    split; [exact (physical_member _ _ _ _ _ Walk)|]. exact (conj No (conj (kept_here _ _) Back)).
Qed.

(* A trace ends at the stopped body, before attaching its actual caller.
   Thus an interior invocation always runs through its return or unwind. *)
Lemma split_command : forall x, @client_command_in Coefficients x ->
  client_command x \/ exists j args k K s,
    x = Running (Invoke j args k) K s /\ coefficient_call j args s.
Proof.
  intros [c K s|e K s|o] Plain; [|now left|contradiction].
  destruct c; try (left;exact Plain).
  destruct Plain as [Permit Outside]. unfold local_step,permitted,reserved_call in Permit.
  lazymatch goal with |- _ (Running (Invoke ?j ?args ?k) _ _) \/ _ =>
    destruct (table_member j) eqn:Test;
    [right; do 5 eexists; exact (conj eq_refl Permit)
    |left; split; [unfold local_step,permitted,reserved_call;rewrite Test,andb_false_r;exact I|exact Outside]]
  end.
Qed.

Lemma trace_prefix : forall E x es t r, coefficient_trace E x es (Stopped (call_outcome t r)) ->
  forall k K, live_client (suspended_call k K x).
Proof.
  intros * Run k K. inversion Run;subst; [destruct r;exact I|].
  destruct x;exact I || contradiction.
Qed.

Lemma term_trace : forall i sigma own k K t r n x es h,
  List.length es <= n -> coefficient_trace (actual i) x es (Stopped (call_outcome t r)) ->
  client_at i (pending_client i sigma own h (suspended_call k K x)) (sigma,suspended_call k K x) ->
  exists events final,
    let target := response_point (actual i) sigma own final k K r 0 in
    physical_path (pending_client i sigma own h (suspended_call k K x)) events target /\
    requests events = requests es /\ keeps_hidden own h final /\
    client_at i target (sigma,ends k K t r).
Proof.
  intros i sigma own k K t r n. induction n as [|n IH]; intros x es h Size Run At.
  all: inversion Run as [|start e y tail stop Plain Step Rest]; subst.
  1,3: exists [],h; split; [destruct r;apply physical_client;constructor|];
     split;[reflexivity|];split;[apply kept_here|destruct r;exact At].
  1: cbn in Size;lia.
  destruct (split_command _ Plain) as [Outside|(j & args & resume & F & s & -> & Member)].
  - assert (One : client_trace (actual i) (suspended_call k K x) [e] (suspended_call k K y)).
    { econstructor; [|intros; eapply NativeUnrTableStack.suspended_step; apply Step|constructor].
      destruct x as [[] G u| |]; exact Outside || contradiction. }
    destruct (trace_client _ _ _ _ _ _ _ One (trace_prefix _ _ _ _ _ Rest k K) At)
      as (next & Walk & Hidden & Seen).
    destruct (IH _ _ _ (proj2 (Nat.succ_le_mono _ _) Size) Rest Seen)
      as (events & final & Path & Paid & Kept & Back).
    exists ([e] ++ events),final. split.
    + exact (physical_join _ _ _ _ _ (physical_client _ _ _ Walk) Path).
    + split; [change (question e ++ requests events = question e ++ requests tail); now rewrite Paid|].
      exact (conj (kept_next _ _ _ _ Hidden Kept) Back).
  - destruct (coefficient_member i sigma own h resume (F ++ Caller k :: K) s j args Member At)
      as (price & u & a & events & next & Body & Walk & Paid & Hidden & Seen).
    destruct (Body resume F (turn (actual i))) as (pre & Steps & Price).
    replace (NativeCxxOrderBridge.turning (actual i) (turn (actual i))) with (actual i) in Steps
      by (generalize (actual i); intros []; reflexivity).
    destruct (split_client _ _ _ _ Steps _ _ Run) as (later & Eq & More).
    assert (Short : List.length later <= n).
    { rewrite Eq,length_app in Size. destruct pre as [|f pre]; [|cbn in Size;lia].
      destruct a as [v|err];inversion Steps; subst; try discriminate.
      exfalso. apply (nested_return j args resume v). now symmetry. }
    assert (Next : client_at i (pending_client i sigma own next (suspended_call k K (ends resume F u a)))
       (sigma,suspended_call k K (ends resume F u a))) by (destruct a; exact Seen).
    destruct (IH _ _ _ Short More Next) as (extra & final & Path & Cost & Kept & Back).
    exists (events ++ extra),final. split.
    + eapply physical_join;[exact Walk|destruct a;exact Path].
    + split; [rewrite Eq;unfold requests in *;now rewrite !flat_map_app,Paid,Price,Cost|].
      exact (conj (kept_next _ _ _ _ Hidden Kept) Back).
Qed.

Theorem projected_members : forall i sigma own entry j args k K M n es tau saved r,
  (NativeUnrMarks.mark_at NativeUnrRun.kernel_marks j,table_member j) = (None,false) ->
  @completed_path_in Coefficients (actual i)
    (Running (NativeUnrRun.kernel_enter j args) [] (State M n)) ->
  client_at i (at_host i sigma own entry (Invoke j args k) K)
    (sigma,Running (Invoke j args k) K (State M n)) ->
  client_return i sigma own entry j args k K es tau saved r ->
  exists events, physical_path (at_host i sigma own entry (Invoke j args k) K)
     events (response_point (actual i) tau own saved k K r 0) /\ requests events = requests es.
Proof.
  intros * Plain (price & u & a & Done) At (-> & Keep & Same & Call & _).
  destruct (entering _ _ _ _ _ _ _ _ _ _ At) as (_ & Initial & _). rewrite Initial in Call.
  destruct (Done (turn (actual i))) as (body & Trace & Cost).
  pose proof (trace_course i (turn (actual i)) _ _ _ Trace sigma) as Run.
  destruct (stopped_table _ _ _ _ _ _ _ _ _ _ _ _ Call Run) as (-> & -> & Paid).
  replace (NativeCxxOrderBridge.turning (actual i) (turn (actual i))) with (actual i) in Trace
    by (generalize (actual i); intros []; reflexivity).
  assert (First : client_trace (actual i) (Running (Invoke j args k) K (State M n))
      [Action Control] (Running (NativeUnrRun.kernel_enter j args) (Caller k :: K) (State M n))).
  { injection Plain as Free Ordinary.
    econstructor; [|intros;reflexivity|constructor].
    split; [unfold local_step,permitted,reserved_call;rewrite Ordinary,andb_false_r;exact I|intros owns _].
    split;[now apply outside_number|].
    cbn [NativeUnrBufferHost.strayb]. now rewrite (outside_number j Free). }
  destruct (trace_client _ _ _ _ _ _ _ First I At) as (next & Head & Hidden & Seen).
  destruct (term_trace i sigma own k K _ _ _ _ _ next (le_n _) Trace Seen)
    as (events & final & Rest & Price & Kept & Back).
  assert (Equal : final = saved).
  { apply (same_client own entry final saved (kept_next _ _ _ _ Hidden Kept) Keep Same).
    destruct Back as ((_ & Visible) & _).
    remember (view NativeUnrBufferSource.kernel_anatomy own saved) as target in Visible |- *.
    destruct r; cbn [snd response_point ends] in Visible; inversion Visible; reflexivity. }
  subst final. exists ([Action Control] ++ events).
  split; [exact (physical_join _ _ _ _ _ (physical_client _ _ _ Head) Rest)|].
  exact (eq_trans Price Paid).
Qed.
