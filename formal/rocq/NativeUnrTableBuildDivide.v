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
  NativeCxxOrderBridge NativeKernelCheckRefinement Normalize NativeUnrBufferStack.
From CppL Require Import NativeUnrTablePathBorrow NativeUnrTablePathCoverage NativeUnrTablePathState.
From CppL Require Import NativeUnrTablePathProduct NativeUnrTableRegistrationReads NativeUnrTableRegistrationRange.
From CppL Require NativeUnrTablePathValue NativeKernelLinearVariable NativeKernelLinearLevels NativeKernelLinearSteps
  NativeKernelLinearValueModel NativeKernelLinearConversion.
From CppL Require Import NativeUnrTablePathConversion NativeUnrTablePathBound NativeUnrTableRangeSteps
  NativeUnrTablePathRank NativeUnrTablePathReturn.
From CppL Require Import NativeUnrTablePathGuard NativeUnrTablePathOutcome NativeUnrTableBuildPrefixExit
  NativeUnrTablePathSelector NativeUnrTablePathQuotient NativeUnrTablePathConvertReturn.
Import BodySteps ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.

From CppL Require Import NativeUnrTableBuildInduction NativeUnrTableBuildOperand NativeUnrTableBuildPrefix
  NativeUnrTableBuildResumeValue NativeUnrTableBuildConvertReturn NativeUnrTableBuildLinks
  NativeUnrTableVariableRejoin NativeUnrTableVariableInvocation NativeUnrTableVariableResult
  NativeUnrTableVariableUnwind NativeUnrTablePathRanges NativeUnrTableValueLookup
  NativeUnrTableBuildCacheRestore NativeUnrTablePathDuplicate NativeUnrTablePathRemainder
  NativeUnrTablePathDivisionReturn NativeUnrTablePathQuotientExit.
Local Abbreviation depth L := (S (max_term_depth L)).
Local Abbreviation frame_heap a M n := (memory (frame_at a M n true)).


(* The four table fields are the ones returned by the division, even
   after the variable scope has restored its caller's fuel and locals. *)
Lemma division_links : forall ds limits G St w s op x y U V ix a L M r b
    slot gen cq gq xc xg rc rg,
  let t := Syntax.Prim op w s [x;y] in
  let R := NativeKernelLinearVariable.variable_registered St w s t in
  (op = Syntax.OQuot \/ op = Syntax.ORem) ->
  Linear.find_var (Linear.svarmap St) w s t = None ->
  division_post ds limits G R w s x y U ->
  NativeKernelLinear.builder_at L a ds limits G r U ->
  builder_links a L slot gen cq gq xc xg rc rg ->
  NativeKernelLinear.builder_at M a ds limits G b V ->
  NativeKernelLinear.eventually (fun fuel =>
    Linear.variable (signature_of ds) (body_of ds) G (depth limits) fuel St w s [t]) (V,ix) ->
  builder_links a M slot gen cq gq xc xg rc rg.
Proof.
  intros * Ops Miss (j & Division) Old
    (D & m & vt & B & tree & X & mx & xt & C & mc & ct & Var & T & Low & Div & Cache & Range)
    New (l & Result).
  set (n := Nat.max j l).
  specialize (Result (S n) ltac:(unfold n;lia)).
  rewrite (NativeKernelLinearVariable.variable_new_model (signature_of ds) (body_of ds) G (depth limits)
    n St w s [t] t eq_refl Miss) in Result.
  specialize (Division n (Nat.le_max_l _ _)).
  assert (Same : U = V).
  { unfold R,t in Division. unfold t in Result.
    destruct Ops as [->| ->]; rewrite Nat.eqb_refl, Bool.eqb_reflx, Division in Result;
      cbn [Linear.is_division andb] in Result;congruence. }
  subst V.
  destruct (builder_tables _ _ _ _ _ _ _ _ _ _ Old New eq_refl eq_refl eq_refl) as (FV & FX & FD).
  exists D,m,vt,B,tree,X,mx,xt,C,mc,ct.
  split; [unfold variable_link,vars;now rewrite FV|].
  split; [exact T|]. split; [exact Low|].
  split; [unfold divisions_field;now rewrite FD|].
  split; [unfold cache_link,values_field;now rewrite FX|].
  unfold range_link,ranges. now rewrite (builder_ranges _ _ _ _ _ _ _ _ _ _ Old New eq_refl).
Qed.

Definition division_evidence a M ds limits G St w s x y r slot gen cq gq xc xg rc rg H out :=
  (exists err, out = rejected err /\ core_error err /\ NativeKernelLinearMembers.moved a M H) \/
  (exists U, out = accepted VUnit /\ division_post ds limits G St w s x y U /\
    NativeKernelLinear.builder_at H a ds limits G (S r) U /\
    builder_links a H slot gen cq gq xc xg rc rg).

(* The two temporary variable calls start only after the actual insertion
   of the quotient. The induction hypothesis is restricted to smaller fuel. *)
Definition quotient_continues i own a ds limits G slot gen cq gq A method part xc xg rc rg :=
  forall r,
    (forall fuel, fuel < S (S (S r)) ->
      waiting_closed i own a ds limits G slot gen cq gq A method part xc xg rc rg fuel) ->
  forall sigma h k K M n p w s x y St tree D m vt X mx xt C mc ct extra caller opening base (callback : closing),
    let call := division_entry a p k in let site := (sigma,Running call K (State M n)) in
    let node := at_host i sigma own h call K in
    let done := division_done i caller opening base sigma own h k K M n a p w s x y ds limits G (S r) St callback in
    client_at i node site -> NativeKernelLinear.builder_at M a ds limits G (S r) St ->
    accounted St -> cache_room extra St -> (Z.of_nat extra <= 3 * 2 ^ 63)%Z ->
    cache_link a M X mx xc xg xt -> range_link a M C mc rc rg ct ->
    resumes i site n done ->
    first_recursive i site (node,[]) own (prefix_return i caller opening base site) k K a p n (S r)
      w s x y cq gq tree 0 D m slot gen vt
      (fun u L => division_model ds limits G St a w s x y u L /\ kept_input a p n w s x y L) ->
    exists head middle, copy_walk (actual i) node head middle /\
      returned_with i site (middle,head) own k K a r
        (division_evidence a M ds limits G St w s x y r slot gen cq gq xc xg rc rg).

Lemma division_at_site : forall i origin first pre base sigma own h k K M n a p r op w s x y
    cq A B method j gq tree dt g D m slot gen vt ds limits G St close stamp xc xg rc rg,
  let c := division_entry a p k in let node := at_host i sigma own h c K in
  let site := (sigma,Running c K (State M n)) in
  owed i ->
  (resumes i site n (division_done i origin pre base sigma own h k K M n a p w s x y ds limits G (S r) St close) ->
   first_recursive i site (node,[]) own (prefix_return i origin pre base site) k K a p n (S r)
     w s x y cq gq tree 0 D m slot gen vt
     (fun u L => division_model ds limits G St a w s x y u L /\ kept_input a p n w s x y L) ->
   exists head middle, copy_walk (actual i) node head middle /\
     returned_with i site (middle,head) own k K a r
       (division_evidence a M ds limits G St w s x y r slot gen cq gq xc xg rc rg)) ->
  followed first pre node -> through_call i origin (table_reply i base) pre site ->
  client_at i node site -> variable_link a M D m slot gen vt ->
  fetch M p = Some (NativeKernelLinear.enc_prim op w s [x;y]) -> root p <> a ->
  NativeKernelLinear.builder_at M a ds limits G (S r) St -> Syntax.int_ty_ok w s = true ->
  NativeKernelLinearValues.key_fits (quotient_key w s x y) ->
  In (S stamp) (NativeUnrBufferStack.automatics K) ->
  division_use i origin pre base sigma own h M n K a p k (S r) w s x y
    cq A B method j gq tree dt g 0 ->
  unit_response i origin pre base sigma own h M n a 449 [RLoc p] k K
    ds limits G (S r) (division_post ds limits G St w s x y) close ->
  definition_answer i origin first own M k K \/
  (exists head middle, copy_walk (actual i) first head middle /\
    returned_with i origin (middle,head) own k K a r
      (division_evidence a M ds limits G St w s x y r slot gen cq gq xc xg rc rg)).
Proof.
  intros * Ow Continue Prior Before Seen Vars Prim Away Model OK Fit Slot Use Reply.
  destruct (division_start i origin pre base sigma own h k K M n a p (S r) op w s x y
    cq A B method j gq tree dt g D m slot gen vt ds limits G St close stamp
    Ow Before Seen Vars Prim Away Model OK Fit Slot Use Reply)
    as [[Bad _]|[Done|[(u & es & rho & saved & Z & clock & err & Ready & Live)|[Finish Fresh]]]].
  - discriminate.
  - left. destruct Done as (u & es & rho & saved & Z & clock & out &
      (After & Run & At & Full) & _ & Case & Body & Debit & Refund).
    rewrite (undo_level _ _ _ _ _ _ _ _ Model Debit) in Refund. injection Refund as <-.
    destruct (join_prefix _ _ _ _ _ _ Prior After) as (tail & -> & Walk).
    exists (combine_turns site base u),(pre ++ tail),rho,saved,clock,out.
    split; [exact Walk|]. split; [exact Full|]. split; [exact At|].
    destruct Case as [Yes|No]; [now left|now right;right].
  - right. exists pre,node. split; [exact (followed_copy _ _ _ _ Prior)|].
    destruct Ready as ((tail & -> & Walk) & Run & At & Full).
    exists (combine_turns site base u),(pre ++ tail),rho,saved,Z,clock,(Thrown err).
    split; [exists tail;now split|]. split; [exact Full|]. split; [exact At|].
    split; [exact Live|discriminate].
  - right. destruct (Continue Finish Fresh)
      as (head & middle & Path & u & history & rho & saved & Z & clock & out &
        (tail & Split & Walk) & Run & At & Live & Post).
    exists (pre ++ head),middle. split; [exact (copy_join _ _ _ _ _ _ (followed_copy _ _ _ _ Prior) Path)|].
    exists (combine_turns site base u),(pre ++ history),rho,saved,Z,clock,out.
    split; [exists tail;split;[rewrite Split;exact (app_assoc _ _ _)|exact Walk]|].
    split; [eapply join_same; [exact Before|exact Run|destruct out;intros [Lost|Lost];discriminate]|].
    exact (conj At (conj Live Post)).
Qed.


Lemma division_answer : forall i origin first pre base sigma own h k K M n a p r op w s x y
    cq A B method j gq tree dt g D m slot gen vt ds limits G St close stamp X mx xt C mc ct xc xg rc rg extra,
  let c := division_entry a p k in let node := at_host i sigma own h c K in
  let site := (sigma,Running c K (State M n)) in
  owed i -> quotient_continues i own a ds limits G slot gen cq gq A method j xc xg rc rg ->
  (forall fuel, fuel < S (S (S r)) ->
     waiting_closed i own a ds limits G slot gen cq gq A method j xc xg rc rg fuel) ->
  accounted St -> cache_room extra St -> (Z.of_nat extra <= 3 * 2 ^ 63)%Z ->
  cache_link a M X mx xc xg xt -> range_link a M C mc rc rg ct ->
  followed first pre node -> through_call i origin (table_reply i base) pre site ->
  client_at i node site -> variable_link a M D m slot gen vt ->
  fetch M p = Some (NativeKernelLinear.enc_prim op w s [x;y]) -> root p <> a ->
  NativeKernelLinear.builder_at M a ds limits G (S r) St -> Syntax.int_ty_ok w s = true ->
  NativeKernelLinearValues.key_fits (quotient_key w s x y) ->
  In (S stamp) (NativeUnrBufferStack.automatics K) ->
  division_use i origin pre base sigma own h M n K a p k (S r) w s x y
    cq A B method j gq tree dt g 0 ->
  unit_response i origin pre base sigma own h M n a 449 [RLoc p] k K
    ds limits G (S r) (division_post ds limits G St w s x y) close ->
  definition_answer i origin first own M k K \/
  (exists head middle, copy_walk (actual i) first head middle /\
    returned_with i origin (middle,head) own k K a r
      (division_evidence a M ds limits G St w s x y r slot gen cq gq xc xg rc rg)).
Proof.
  intros * Ow Continue IH Account Space Max Cache Range Prior Before Seen Vars Prim Away Model OK Fit Slot Use Reply.
  exact (division_at_site i origin first pre base sigma own h k K M n a p r op w s x y
    cq A B method j gq tree dt g D m slot gen vt ds limits G St close stamp xc xg rc rg Ow
    (Continue r IH sigma h k K M n p w s x y St tree D m vt X mx xt C mc ct
      extra origin pre base close Seen Model Account Space Max Cache Range)
    Prior Before Seen Vars Prim Away Model OK Fit Slot Use Reply).
Qed.

Theorem finish_selected_at : forall i own a ds limits G slot gen cq gq A method part xc xg rc rg,
  owed i -> fit (environment i) ->
  (forall r,
    (forall fuel, fuel < S (S (S r)) ->
      waiting_closed i own a ds limits G slot gen cq gq A method part xc xg rc rg fuel) ->
  forall sigma h k K M n p op w s x y St tree D m vt X mx xt C mc ct extra caller opening base (callback : closing),
    let call := division_entry a p k in let site := (sigma,Running call K (State M n)) in
    let node := at_host i sigma own h call K in
    let done := division_done i caller opening base sigma own h k K M n a p w s x y ds limits G (S r) St callback in
    client_at i node site -> NativeKernelLinear.builder_at M a ds limits G (S r) St ->
    fetch M p = Some (NativeKernelLinear.enc_prim op w s [x;y]) ->
    (op = Syntax.OQuot \/ op = Syntax.ORem) ->
    S (List.length (Linear.svalues St)) <= 2 * List.length (Linear.svars St) + extra ->
    accounted St -> cache_room extra St -> (Z.of_nat extra <= 3 * 2 ^ 63)%Z ->
    cache_link a M X mx xc xg xt -> range_link a M C mc rc rg ct ->
    resumes i site n done ->
    first_recursive i site (node,[]) own (prefix_return i caller opening base site) k K a p n (S r)
      w s x y cq gq tree 0 D m slot gen vt
      (fun u L => division_model ds limits G St a w s x y u L /\ kept_input a p n w s x y L) ->
    exists head middle, copy_walk (actual i) node head middle /\
      returned_with i site (middle,head) own k K a r
        (division_evidence a M ds limits G St w s x y r slot gen cq gq xc xg rc rg)) ->
  finish_division i own a ds limits G slot gen cq gq A method part xc xg rc rg.
Proof.
  intros * Ow Fit Continue budget IH sigma h k K M n ty p St prior w s poly index fs coefficient ts terms
    tree dt B extra op lhs rhs q cmd site first close At Builder Account Past Poly Position Nonempty
    Ty Away Mono Far OK Room Max Selected Pick.
  pose proof (selected_operands w s fs) as Shape. rewrite Pick in Shape.
  destruct Shape as [Shape Ops]. subst fs.
  destruct Selected as
    (fuel & policy & trace & tau & held & H & d & R & f & idx & b & sf & single & x & y & z & ix &
     D & m & vt & X & mx & xt & C & mc & ct & history & past & initial & Budget & Positive &
     Low & High & Next & Old & Early & Layout & Moved & Current & Size & Small & Length & Missing &
     XR & CR & Vars & Kept & Idx & GotTy & Terms & Walk & Run & Seen & Cut & Prefix & Choice & Branch).
  destruct fuel as [|r]; [lia|]. subst budget.
  set (t := Syntax.Prim op w s [lhs;rhs]).
  set (U := NativeKernelLinearVariable.variable_registered St w s t).
  set (F := Automatic sf :: Automatic b :: Automatic idx :: Automatic f :: division_stack n k K).
  destruct (division_chosen i site first trace policy tau own held H d F a n f idx b sf ty q Return ix
    op w s lhs rhs (S r) cq A B method part gq tree dt 0 D m slot gen vt ds limits G U initial past close
    Walk Run Seen Vars GotTy Terms Current Ops Choice)
    as (cl & es & saved & g & Reached & Full & Here & Linked & VarN & Prim & Other & Built & Good & Key & Use & Reply).
  set (ptr := prim_at (at_cell b) (generation cl)).
  set (cell := Cell 0 (VPtr (Some ptr))).
  set (pointed := (S d,cell) :: H).
  set (ret := definition_resume true a ty q Return n f idx b sf (S d)).
  destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Current) as (fields & Get).
  assert (Last : a < S d)
    by exact (NativeCxxLogic.fetch_root _ _ _ _ Get (running_below _ _ _ _ _ _ _ _ Seen)).
  assert (Same : NativeUnrTableBuildCacheRestore.retained a R pointed).
  { apply retain_fields.
    all: unfold pointed;rewrite Layout;unfold frame_at; cbn [born memory next];
      rewrite !NativeCxxLogic.fetch_there by (change (root _) with a;lia);reflexivity. }
  destruct Same as (CX & CR' & _).
  destruct (proj1 Past) as [l Steps].
  pose proof (accounted_each _ _ _ _ l w s _ _ _ _ (Steps l (le_n l)) Account) as Now.
  pose proof (proj2 (each_accounts _ _ _ _ l w s _ _ _ _
    (proj1 (proj2 (translation_accounts _ _ _ _ l))) (Steps l (le_n l)) (proj1 Account))) as Growth.
  pose proof (cache_after _ _ _ _ Room Growth) as Space. rewrite Nat.add_0_r in Space.
  assert (Spare : S (List.length (Linear.svalues U)) <= 2 * List.length (Linear.svars U) + extra).
  { unfold U,NativeKernelLinearVariable.variable_registered. unfold cache_room in Space.
    destruct w; cbn [Linear.bound Linear.constrain Linear.with_cons Linear.with_varmap Linear.with_var
      Linear.svars Linear.svalues]; rewrite length_app; cbn [List.length]; lia. }
  destruct (division_at_site i site first (trace ++ es) policy tau own saved ret (Automatic (S d) :: F)
    pointed (selector_clock (S d) op) a ptr r op w s lhs rhs cq A B method part gq tree dt g D m slot gen vt
    ds limits G U close d xc xg rc rg Ow
    (Continue r IH tau saved ret (Automatic (S d) :: F) pointed (selector_clock (S d) op)
      ptr op w s lhs rhs U tree D m vt X mx xt C mc ct extra site (trace ++ es) policy close Here Built
      Prim Ops Spare (accounted_bound St w s t Now) (cache_bound extra St w s t Space) Max
      (CX _ _ _ _ _ XR) (CR' _ _ _ _ _ CR))
    Reached Full Here VarN Prim Other Built Good Key
    (or_introl eq_refl) Use Reply) as [EarlyEnd|LateEnd].
  - exists [],first. split.
    { apply followed_copy. exists []. split; [apply physical_client;constructor|reflexivity]. }
    destruct (definition_returns i site first own true a ty q Return n f idx b sf (S d) cell H F ix Idx EarlyEnd)
      as (base & endtrace & rho & entry & endc & [v|e] & Taken & Path & End & _).
    + destruct (variable_clean i sigma own h k K M n a ty p ds limits G (S (S r)) St prior w s poly index
        [t] coefficient ts terms slot gen cq gq A method part xc xg rc rg endtrace base rho entry H endc
        R (S r) f idx b sf x y z single v D m vt B tree X mx xt C mc ct Ow Fit At Builder Account Past
        Poly Position Nonempty Ty Away Mono Far OK Low High Next Old Early Layout
        (NativeKernelLinearConstraints.builder_level _ _ _ _ _ _ _ Current) Vars (proj1 Linked)
        (proj1 (proj2 Linked)) (proj2 (proj2 Kept)) XR CR Taken Path End)
        as (plan & trace' & final & held' & L & tick & out & Physical & Course & Back & Post & Links).
      exists plan,trace',final,held',(State L tick),out.
      split; [exists trace';now split|]. split; [exact Course|]. split; [exact Back|]. split; [exact Post|].
      intros j Eq. destruct (Links j Eq) as
        (V & count' & vars' & B' & tree' & keys & ver & X' & mx' & xt' & C' & mc' & ct' & Carry & Cache & Range).
      destruct (carried_tables _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Carry) as
        (Var & T & Bl & Field).
      exists V,count',vars',B',tree',X',mx',xt',C',mc',ct'.
      exact (conj Var (conj T (conj Bl (conj Field (conj Cache Range))))).
    + destruct (variable_throw i sigma own h k K M n a ty p ds limits G (S (S r)) St prior w s
        poly index [t] coefficient ts terms endtrace base rho [sf;b;idx;f] e (State H endc) entry Ow Fit At
        Builder Account Past Poly Position Nonempty Ty Away Mono Far OK Taken Path End)
        as (plan & trace' & final & held' & state' & Physical & Course & Back & Post).
      exists plan,trace',final,held',state',(Thrown e).
      split; [exists trace';now split|]. split; [exact Course|]. split; [exact Back|].
      split; [exact Post|discriminate].
  - destruct LateEnd as (head & middle & Path & base & more & picks & last & Q & clock & answer &
      Trail & Course & Back & Level & Yes).
    exists head,middle. split; [exact Path|].
    refine (finish_links i sigma own h k K M n a ty p ds limits G (S (S r)) St prior w s
      poly index [t] coefficient ts terms (middle,head) true f idx b sf (S d) r slot gen cq gq xc xg rc rg
      Ow Fit At Builder Account Past Poly Position Nonempty Ty Away Mono Far OK _).
    exists base,more,picks,last,Q,clock,answer.
    split; [exact Trail|]. split; [exact Course|]. split; [exact Back|]. split; [exact Level|].
    intros out Eq. destruct (Yes out Eq) as [(err & Bad & Valid & cl' & ->)|(V & _ & Div & Ready & Links)].
    + left. exists err,cell,single,x,y,z,(update a cl' R).
      refine (conj Bad (conj Valid (conj Low (conj High (conj Next (conj Old
        (conj Early (conj (Nat.lt_neq _ _ Last) _)))))))).
      unfold pointed. rewrite Layout. unfold frame_at. cbn [born memory next].
      rewrite !NativeUnrTableTree.update_cons_ne by lia. reflexivity.
    + right. intros L fuel W j New Event.
      exact (division_links ds limits G St w s op lhs rhs V W j a Q L (S r) fuel
        slot gen cq gq xc xg rc rg Ops Missing Div Ready Links New Event).
Qed.

Theorem finish_selected : forall i own a ds limits G slot gen cq gq A method part xc xg rc rg,
  owed i -> fit (environment i) ->
  quotient_continues i own a ds limits G slot gen cq gq A method part xc xg rc rg ->
  finish_division i own a ds limits G slot gen cq gq A method part xc xg rc rg.
Proof.
  intros * Ow Fit Continue.
  apply (finish_selected_at i own a ds limits G slot gen cq gq A method part xc xg rc rg Ow Fit).
  intros r IH sigma h k K M n p op w s x y St tree D m vt X mx xt C mc ct extra caller opening base
    callback call site node done Seen Model _ _ _.
  exact (Continue r IH sigma h k K M n p w s x y St tree D m vt X mx xt C mc ct
    extra caller opening base callback Seen Model).
Qed.

Theorem value_to_quotient : forall i sigma own h k K M n a term ty ds limits G r St x w s
    D m slot gen vt B cq gq tree A method part X mx xc xg xt C mc rc rg ct extra,
  let cmd := builder_value a term ty k in
  let origin := (sigma,Running cmd K (State M n)) in
  let first := at_host i sigma own h cmd K in
  quotient_continues i own a ds limits G slot gen cq gq A method part xc xg rc rg ->
  owed i -> fit (environment i) -> client_at i first origin ->
  NativeKernelLinear.builder_at M a ds limits G r St -> accounted St ->
  fetch M term = Some (enc_of_term x) -> root term <> a -> NativeKernelTrees.term_fits x ->
  fetch M ty = Some (type_value w s) -> root ty <> a -> fits_width w ->
  variable_link a M D m slot gen vt -> table_in (memory B) cq gq tree ->
  NativeCxxLogic.below (next B) (memory B) ->
  fetch M (divisions_field a) = Some (map_value T_divisions (rows tree)) ->
  cache_link a M X mx xc xg xt -> range_link a M C mc rc rg ct ->
  cache_room extra St -> (Z.of_nat extra <= 3 * 2 ^ 63)%Z ->
  complete_value i own origin first k K M n a ds limits G r St x w s slot gen cq gq xc xg rc rg.
Proof.
  intros * Continue Ow Fit At Start Account Input Apart Size TypeAt Away Width Vars Table Low Div Cache Ranges Room Max.
  exact (value_induction i sigma own h k K M n a term ty ds limits G r St x w s
    D m slot gen vt B cq gq tree A method part X mx xc xg xt C mc rc rg ct extra
    (finish_selected i own a ds limits G slot gen cq gq A method part xc xg rc rg Ow Fit Continue)
    Ow Fit At Start Account Input Apart Size TypeAt Away Width Vars Table Low Div Cache Ranges Room Max).
Qed.
