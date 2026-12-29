(* A missing quotient reaches the duplicate guard in the same execution.
   Keep every intervening failure and the prefix of paid requests. *)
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
From CppL Require Import NativeUnrTablePathConversion NativeUnrTablePathBound NativeUnrTableRangeSteps
  NativeUnrTablePathRank NativeUnrTablePathReturn.
From CppL Require Import NativeUnrTablePathPrepared NativeUnrTablePathGuard NativeUnrTablePathContinuation.
From CppL Require Import NativeUnrTablePathQuotient NativeUnrTablePathSingleton.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation source i pi := (course drawing reply event count (stepping i) pi).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Abbreviation host_walk := (walk NativeUnrBufferEndpoint.point event NativeUnrBufferEndpoint.stepP).

Lemma extend_observation : forall first history p es q,
  following first history p -> followed p es q -> following first (history ++ es) q.
Proof.
  intros * Route (fs & Walk & Paid). exact (extend_part _ _ _ _ _ _ Route Walk Paid).
Qed.

Lemma join_observation : forall first history p tail q,
  following first history p -> following (p,history) tail q -> following first tail q.
Proof.
  intros * Route (fs & -> & After). exact (extend_observation _ _ _ _ _ Route After).
Qed.

Lemma extend_gate : forall i origin first own close policy history sigma saved k K M f r pre p,
  following first pre p ->
  gate_end i origin (p,pre) own close policy history sigma saved k K M f r ->
  gate_end i origin first own close policy history sigma saved k K M f r.
Proof.
  intros * Before (After & Result). split; [eapply join_observation; eassumption|exact Result].
Qed.

Definition rejected_bound i origin first close :=
  exists own policy history sigma held k K M f err,
    core_error err /\
    gate_end i origin first own close policy history sigma held k K M f (Normal (rejected err)).

Definition end_of_registration i origin first close a fuel :=
  (exists own, at_limit i origin first own close) \/
  (exists own k K, division_exit i origin first own close k K a fuel).

Lemma second_selection : forall i origin first pre base sigma own h H d K a b c factors ix w s x y fuel
    cq A B method j gq tree dt D m slot gen vt ds limits G St initial past close,
  let u := quotient w s x y in
  owed i -> following first pre (at_host i sigma own h c K) ->
  selected_call i origin pre base sigma own h H d K a b c factors ix w s [u] fuel
    cq A B method j gq tree dt 0 D m slot gen vt ds limits G (after_quotient St w s x y)
    initial past close ->
  end_of_registration i origin first close a fuel.
Proof.
  intros * Ow Route Select.
  assert (Divide : branch w s [u] = Divide Syntax.OQuot x y).
  { unfold branch,u,quotient. rewrite Nat.eqb_refl. destruct s; reflexivity. }
  unfold selected_call in Select. rewrite Divide in Select.
  destruct (division_walk i origin pre base sigma own h H d K a b c
    Syntax.OQuot w s x y fuel cq A B method j gq tree dt D m slot gen vt ds limits G
    (after_quotient St w s x y) initial past close Ow
    (proj2 Select)) as (cl & k & es & saved & _ & _ & Walk & _ & _ & Visit).
  pose proof (extend_client _ _ _ _ _ Route Walk) as Called.
  destruct (repeated_guard i origin _ own close _ _ a _ _ fuel w s x y
    cq gq tree D m slot gen vt ds limits G St Visit) as [[Empty Limit]|Exit].
  - left. exists own. destruct Limit as (policy & history & rho & held & F & M & ticket & fail & End).
    exists policy,history,rho,held,F,M,ticket,fail. eapply extend_gate; eassumption.
  - right. exists own,k,(Automatic d :: K).
    destruct Exit as (policy & history & rho & held & M & ticket & r & End & Rest).
    exists policy,history,rho,held,M,ticket,r. split; [eapply extend_gate; eassumption|exact Rest].
Qed.

Definition quotient_write i origin first close a fuel :=
  (exists own, stopped_quotient i origin first own close) \/
  rejected_bound i origin first close \/ end_of_registration i origin first close a fuel.

(* The exact client and both physical calls of constrain are contained
   in bound_transition. After either failure no selection occurs. *)
Lemma quotient_bound : forall i origin first pre policy initial past sigma own held M f ix a b h K index key frame t ty factors
    kind cur test ok bad result yes no rest cont ret w s x y fuel cq A B method j gq tree dt D m slot gen vt
    ds limits G St close,
  let u := quotient w s x y in
  let before := Linear.with_div St w s u in
  owed i -> following first pre initial ->
  bound_transition i origin (pre ++ past) policy initial past sigma own held M f ix a b h K index key frame t ty factors
    kind cur test ok bad result yes no rest cont ret w s [u] fuel cq A B method j gq tree dt 0 D m slot gen vt
    ds limits G before close ->
  quotient_write i origin first close a fuel.
Proof.
  intros * Ow Prior (k & es & entry & ns & tau & H & d & r & cl & _ & _ & _ & _ & _ & _ & _ & _ &
    Through & At & _ & _ & _ & Walk & Closed & _ & Case).
  pose proof (extend_observation _ _ _ _ _ Prior Walk) as Route.
  rewrite !app_assoc in Route.
  destruct r as [v|err].
  2: { left. exists own,policy,(((pre ++ past) ++ es) ++ ns),tau,(replaced a cl d entry),K,H,d,err.
       exact (conj Route (conj Through (conj At Closed))). }
  right. destruct Case as (fs & saved & _ & [(-> & Steps & _ & _ & _ & _ & _ & Select)|(err & -> & Core & _)]).
  - right. refine (second_selection i origin first ((((pre ++ past) ++ es) ++ ns) ++ fs)
      policy tau own saved H (S d) K a b _ factors ix w s x y fuel
      cq A B method j gq tree dt D m slot gen vt ds limits G St initial
      (((past ++ es) ++ ns) ++ fs) close Ow _ _).
    + exact (extend_client _ _ _ _ _ Route Steps).
    + exact Select.
  - left. exists own,policy,(((pre ++ past) ++ es) ++ ns),tau,(replaced a cl d entry),k,K,H,d,err.
    split; [exact Core|]. exact (conj Route (conj Through (conj At Closed))).
Qed.

Lemma registered_write : forall i origin first pre start initial a D m action part slot gen vt addr idx w s x y ix
    fuel cq A B method j gq tree dt ds limits G St close,
  let u := quotient w s x y in
  let before := Linear.with_div St w s u in
  owed i -> following first pre initial ->
  written_product i origin pre start initial a D m action part slot gen vt addr idx w s [u] ix
    fuel cq A B method j gq tree dt ds limits G before close ->
  quotient_write i origin first close a fuel.
Proof.
  intros * Ow Prior (sigma & own & entry & K & M & c & b & frame & t & ty & factors & kind & cur &
    test & ok & bad & result & yes & no & rest & cont & ret & trail & policy & es & tau & saved &
    N & f & r & final & vt' & physical & events & _ & _ & _ & _ & Run & Delivered & Steps & _ & Closed & Return).
  destruct r as [v|err].
  2: { left. exists own,policy,((pre ++ trail) ++ es),tau,(at_clock saved f),K,N,f,err.
       destruct (Delivered A) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & At & _).
       split; [rewrite <- app_assoc; exact (extend_observation _ _ _ _ _ Prior Steps)|].
       exact (conj Run (conj At Closed)). }
  destruct Return as (_ & _ & h & ns & entered & more & held & paid & prior & answer &
    _ & _ & _ & _ & Suffix).
  destruct (single_result i N f ix) as [[P d] [value|err]] eqn:One.
  - destruct Suffix as (_ & _ & _ & _ & _ & _ & Bound & _).
    rewrite <- !app_assoc in Bound.
    refine (quotient_bound i origin first pre policy initial (trail ++ es ++ ns ++ more)
      tau own held N f ix a b h (Automatic f :: K) (at_cell idx) (at_cell addr) frame t ty factors
      kind cur test ok bad result yes no rest cont ret w s x y fuel cq A B method j gq tree dt
      (memory (blocks final)) (next (blocks final)) slot gen vt' ds limits G St close Ow Prior Bound).
  - destruct Suffix as ((_ & _ & At & _) & _ & Walk & Through & _ & Done & _).
    left. exists own,policy,((((pre ++ trail) ++ es) ++ ns) ++ more),tau,held,(Automatic f :: K),P,d,err.
    pose proof (extend_observation _ _ _ _ _ Prior Walk) as Way. rewrite !app_assoc in Way.
    exact (conj Way (conj Through (conj At Done))).
Qed.

Theorem quotient_registration : forall i origin first own close k K a p n
    D m slot gen vt cq gq tree w s x y ds limits G budget St,
  let initial := Linear.with_div St w s (quotient w s x y) in
  owed i ->
  registered_quotient i origin first own close k K a p n
    D m slot gen vt cq gq tree w s x y ds limits G budget initial ->
  quotient_write i origin first close a budget.
Proof.
  intros * Ow (plan & history & sigma & held & M & c & f & dt & g & A & B & method & j & tail &
    Route & _ & xs & es & events & saved & test & ok & bad & result & yes & no &
    -> & _ & _ & _ & Free & Quiet & Prefix & Current & Registration).
  pose proof (extend_part _ _ _ es _ _ Route (physical_client _ _ _ Prefix)
    (eq_trans Quiet (eq_sym Free))) as Near.
  destruct Registration as [(F & stamp & (tau & other & final & [L d] & err & more & Walk & Through & End) & Resume & Slot)|Written].
  - left. exists other,plan,((history ++ es) ++ more),tau,final,F,L,d,err.
    assert (Full : through_call i origin (table_reply i plan) ((history ++ es) ++ more)
      (tau,Unwound err F (State L d))).
    { apply keep_course; [|intros [Lost|Lost]; discriminate].
      eapply course_app; [exact (proj1 (proj1 Current))|exact (Through _)]. }
    split; [exact (extend_client _ _ _ _ _ Near Walk)|].
    exact (conj Full (conj End (Resume _ _ _ Full Slot))).
  - eapply registered_write; [exact Ow|exact Near|exact Written].
Qed.

Definition terminal_status i a fuel M f r :=
  (exists err, r = Thrown err) \/
  (exists err, r = Normal (rejected err) /\ core_error err) \/
  (exists msg c, (msg = exhausted \/ msg = full_message) /\
    r = diagnostic_result (actual i) c msg /\ f = diagnostic_clock (actual i) c msg) \/
  (r = Normal (accepted VUnit) /\ NativeKernelLinear.level_at M a fuel).

Definition recorded_gate i site first done a fuel :=
  exists own policy history sigma held k K M f r,
    gate_end i site first own done policy history sigma held k K M f r /\
    terminal_status i a fuel M f r.

Lemma recorded_limit : forall i site first own done a fuel,
  at_limit i site first own done -> recorded_gate i site first done a fuel.
Proof.
  intros * (policy & history & sigma & held & K & M & c & fail & End).
  exists own,policy,history,sigma,held,fail,K,M,(diagnostic_clock (actual i) c exhausted),
    (diagnostic_result (actual i) c exhausted).
  split; [exact End|]. right. right. left. exists exhausted,c. now repeat split; left.
Qed.

Lemma recorded_failure : forall i site first own done a fuel,
  stopped_quotient i site first own done -> recorded_gate i site first done a fuel.
Proof.
  intros * (plan & history & sigma & held & K & M & c & err & End).
  exists own,plan,history,sigma,held,Return,K,M,c,(Thrown err).
  split; [exact End|]. left. now exists err.
Qed.

Lemma recorded_write : forall i site first done a fuel,
  quotient_write i site first done a fuel -> recorded_gate i site first done a fuel.
Proof.
  intros * [(own & Stop)|[Bad|[(own & Limit)|(own & k & K & Exit)]]].
  - exact (recorded_failure _ _ _ _ _ _ _ Stop).
  - destruct Bad as (own & policy & history & sigma & held & k & K & M & f & err & Core & End).
    exists own,policy,history,sigma,held,k,K,M,f,(Normal (rejected err)).
    split; [exact End|]. right. left. now exists err.
  - exact (recorded_limit _ _ _ _ _ _ _ Limit).
  - destruct Exit as (policy & history & sigma & held & M & f & r & End & Level & [Good|Thrown]).
    + exists own,policy,history,sigma,held,k,K,M,f,r. split; [exact End|].
      right. right. right. exact (conj Good Level).
    + exists own,policy,history,sigma,held,k,K,M,f,r. split; [exact End|]. now left.
Qed.

Lemma temporary_terminal : forall input i site first own done k K a p n
    D m slot gen vt cq gq t w s x y ds limits G budget St,
  let initial := Linear.with_div St w s (quotient w s x y) in
  owed i ->
  prepared_progress input i site first own done k K a p n
    D m slot gen vt cq gq t w s x y ds limits G budget initial ->
  recorded_gate i site first done a (Nat.pred budget) \/
  exists r ix L, budget = S r /\
    assign false input (NativeKernelLinearRanges.fuel_place a) (V_index r) = Some L /\ Linear.find_var (Linear.svarmap initial) w s (quotient w s x y) = Some ix /\
    returned_quotient L i site first own k K a D m slot gen vt cq gq t w s x y r ix.
Proof.
  intros * Ow Progress. destruct budget as [|r].
  { left. exact (recorded_limit _ _ _ _ _ _ _ Progress). }
  destruct Progress as (L & Updated & [Stop|Lookup]).
  { left. exact (recorded_failure _ _ _ _ _ _ _ Stop). }
  destruct (Linear.find_var (Linear.svarmap initial) w s (quotient w s x y)) as [ix|] eqn:Search.
  - right. exists r,ix,L. exact (conj eq_refl (conj Updated (conj eq_refl Lookup))).
  - left. destruct Lookup as [(plan & history & sigma & held & F & M & c & fail & End)|New].
    + exists own,plan,history,sigma,held,fail,F,M,(diagnostic_clock (actual i) c full_message),
        (diagnostic_result (actual i) c full_message).
      split; [exact End|]. right. right. left. exists full_message,c. now repeat split; right.
    + apply recorded_write. eapply quotient_registration; [exact Ow|exact New].
Qed.

(* Both cases return to the exact caller of the by-value overload. In
   the hit case the full interval has a physical path, including the
   final read. On a miss keep the physical path to the last observed
   exit and the WP suffix on precisely that execution. *)
Definition landing_step := bool -> nat -> (nat -> nat) -> list event ->
  (nat -> nat) -> hstore -> (rv -> command) -> NativeCxxLogic.heap -> nat -> ending rv -> Prop.

Definition landed_through (step : landing_step) (kept : NativeCxxLogic.heap -> Prop) i origin first own (close : closing) k K a p n fuel
    w s x y cq gq tree D m slot gen vt ds limits G St :=
  let q := at_cell (quotient_cell (S (S n))) in
  let F := Automatic (root q) :: division_stack n k K in
  let u := quotient w s x y in let initial := Linear.with_div St w s u in
  exists r M plan opening sigma h f ret policy es tau saved N d z,
    let start := S (S f) in
    let cmd := Invoke 443 (prepared_args a p w s x y) ret in
    let site := (sigma,Running cmd F (State M (S start))) in
    let turns := combine_turns site plan policy in
    let dst := (tau,ends ret F (State N d) z) in
    let reply := response_point (actual i) tau own saved ret F z 0 in
    fuel = S r /\ division_model ds limits G St a w s x y r M /\
    quotient_callback a p n ret /\ kept M /\
    (exists cell, N = update a cell M) /\
    following first opening (at_host i sigma own h cmd F) /\
    through_call i origin (table_reply i plan) opening site /\
    through_call i site (table_reply i policy) es dst /\
    through_call i origin (table_reply i turns) (opening ++ es) dst /\
    client_at i reply dst /\ close turns (opening ++ es) dst /\
    ((exists ix j node t pos dt g A B method tick,
        z = Normal (as_index ix) /\ following first (opening ++ es) reply /\
        Linear.find_var (Linear.svarmap initial) w s u = Some ix /\
        nth_error (rows vt) j = Some (enc_typed w s u,V_index ix) /\
        nth_error (cells vt) j = Some node /\ reads_index (actual i) D m node ix /\
        NativeKernelLinear.level_at N a r /\
        NativeKernelLinear.builder_at N a ds limits G r initial /\
        rows t = insert_at pos (division_row (quotient_key w s x y)) (rows tree) /\
        linked (Site (divisions_field a) cq A B method tick) saved gq t dt g /\
        registered a t N 0 /\ variable_link a N D (S m) slot gen vt /\
        step true r turns (opening ++ es) tau saved ret N d z) \/
     (exists prefix suffix other rho held call J L c result,
        let exit := (rho,ends call J (State L c) result) in
        let point := response_point (actual i) rho other held call J result 0 in
        es = prefix ++ suffix /\
        following first (opening ++ prefix) point /\
        through_call i site (table_reply i policy) prefix exit /\ client_at i point exit /\
        through_call i exit (table_reply i policy) suffix dst /\
        terminal_status i a (Nat.pred r) L c result /\
        (exists cell, N = update a cell M) /\ S start < d /\
        NativeUnrTablePathOutcome.member_outcome i a ds limits G r (RInt (KU 32))
          (quotient_post ds limits G initial w s x y) es N z /\
        step false r turns (opening ++ es) tau saved ret N d z)).

Definition landed_with := landed_through (fun _ _ _ _ _ _ _ _ _ _ => True).
Definition landed := landed_with (fun _ => True).

Theorem terminal_kept : forall (kept : NativeCxxLogic.heap -> Prop) i origin first own close k K a p n fuel
    w s x y cq gq tree D m slot gen vt ds limits G St,
  owed i ->
  entered_with kept i origin first own close k K a p n fuel
    w s x y cq gq tree D m slot gen vt ds limits G St ->
  landed_with kept i origin first own close k K a p n fuel
    w s x y cq gq tree D m slot gen vt ds limits G St.
Proof.
  intros * Ow (r & M & plan & opening & sigma & h & f & t & dt & g & A & B & method & j & pos & ret &
    -> & Model & Callback & Retained & Added & Way & Current & _ & (mark & Finish & Slot) & _ & Progress).
  set (q := at_cell (quotient_cell (S (S n)))).
  set (F := Automatic (root q) :: division_stack n k K).
  set (start := S (S f)).
  set (cmd := Invoke 443 (prepared_args a p w s x y) ret).
  set (site := (sigma,Running cmd F (State M (S start)))).
  set (node := at_host i sigma own h cmd F).
  set (initial := Linear.with_div St w s (quotient w s x y)).
  set (done := quotient_completed i origin opening plan site own h ret F a M start
    ds limits G r initial w s x y close).
  exists r,M,plan,opening,sigma,h,f,ret.
  destruct (temporary_terminal M i site (node,[]) own done ret F a p start
    D m slot gen vt cq gq t w s x y ds limits G r St Ow Progress) as [Stopped|Found].
  - destruct Stopped as (other & policy & prefix & rho & held & call & J & L & c & result &
      ((trail & -> & After) & End & At & suffix & tau & N & d & z & cl &
        Rest & Local & Full & Back & Put & Later & Good & Closed) & Status).
    exists policy,(trail ++ suffix),tau,(replaced a cl d h),N,d,z.
    split; [reflexivity|]. split; [exact Model|].
    split; [exact Callback|]. split; [exact Retained|]. split; [exact Put|].
    split; [exact Way|]. split; [exact (proj1 Current)|].
    split; [exact Local|]. split; [exact Full|]. split; [exact Back|]. split; [exact Closed|].
    right. exists trail,suffix,other,rho,held,call,J,L,c,result.
    split; [reflexivity|]. split; [exact (extend_observation _ _ _ _ _ Way After)|].
    exact (conj End (conj At (conj Rest (conj Status (conj Put (conj Later (conj Good I))))))).
  - destruct Found as (r' & ix & L & -> & Down & Search & policy & es & tau & held & z & row & N & d &
      dt' & g' & A' & B' & op & tick & Row & Here & Read & Level & Up & (trail & -> & After) &
      Local & Back & Link & Count & Live).
    pose proof (proj2 (proj2 (NativeKernelLinearRanges.builder_fuel _ _ _ _ _ _ _ (proj2 Model)))) as Bound.
    destruct (NativeKernelLinearRanges.builder_fuel_set _ _ _ _ _ _ _ r' L
      (proj2 Model) (Nat.le_trans _ _ _ (Nat.le_succ_diag_r r') Bound) Down) as (Scoped & Lower).
    destruct (NativeKernelLinearRanges.builder_fuel_set _ _ _ _ _ _ _ (S r') N Scoped Bound Up)
      as (Builder & cl & Raised).
    assert (Put : exists cell, N = update a cell M).
    { rewrite Raised. exact (NativeKernelLinearMembers.moved_step _ _ _ _ Lower). }
    pose proof (join_same _ _ _ _ _ _ _ _ (proj1 Current) Local
       ltac:(intros [Lost|Lost]; discriminate)) as Whole.
    exists policy,trail,tau,held,N,d,(Normal (as_index ix)).
    split; [reflexivity|]. split; [exact Model|].
    split; [exact Callback|]. split; [exact Retained|]. split; [exact Put|].
    split; [exact Way|]. split; [exact (proj1 Current)|].
    split; [exact Local|]. split; [exact Whole|]. split; [exact Back|].
    split; [exact (Finish _ _ _ Whole Slot)|].
    left. exists ix,z,row,t,pos,dt',g',A',B',op,tick.
    split; [reflexivity|]. split; [exact (extend_observation _ _ _ _ _ Way After)|].
    split; [exact Search|]. split; [exact Row|]. split; [exact Here|]. split; [exact Read|].
    exact (conj Level (conj Builder (conj Added (conj Link (conj Count (conj Live I)))))).
Qed.

Theorem recursive_terminal : forall i origin first own close k K a p n fuel
    w s x y cq gq tree D m slot gen vt ds limits G St,
  owed i ->
  entered_quotient i origin first own close k K a p n fuel
    w s x y cq gq tree D m slot gen vt ds limits G St ->
  landed i origin first own close k K a p n fuel
    w s x y cq gq tree D m slot gen vt ds limits G St.
Proof. exact (terminal_kept (fun _ => True)). Qed.
