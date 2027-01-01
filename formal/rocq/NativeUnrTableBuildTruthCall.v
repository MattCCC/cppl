From Stdlib Require Import List String Bool ZArith Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxSemantics
  NativeCxxValue NativeCxxPlatform NativeCxxMachine NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelInterface NativeKernelLinearState NativeKernelOrderedTable
  NativeUnrTarget NativeUnrMachine NativeUnrLibrary NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform
  NativeUnrKernelMembers NativeUnrPlatforms NativeUnrBufferMachine NativeUnrTableLogic NativeUnrTableSearch
  NativeUnrTablePicks NativeUnrTablePickedHost NativeUnrTableRangeSteps NativeUnrTableBuilder NativeUnrTableBirth
  NativeUnrTableArguments NativeUnrTableClientPath NativeUnrTableRegistrationConstrain
  NativeUnrTablePathStep NativeUnrTableBuildPrefix.
From CppL Require NativeUnrSource NativeUnrRun NativeUnrMarks NativeUnrBufferEndpoint NativeUnrBufferHost
  NativeCxxLogic NativeCxxHeapLogic NativeKernelLinear NativeKernelTrees Linear.
Import BodySteps ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Opaque NativeUnrMarks.iterator_here NativeUnrMarks.table_here NativeUnrMarks.declared_class
  NativeUnrMarks.table_entry NativeUnrMarks.given_here.

From CppL Require Import NativeUnrTableBuildProposition NativeUnrTableBuildEqualityInputs
  NativeUnrTableBuildValue NativeUnrTableBuildLinks NativeUnrTableBuildOperand NativeUnrTableBuildRunFinish
  NativeUnrTableBuildEmpty NativeUnrTableBuildText NativeUnrTableSubtractText NativeUnrTableValueLookup
  NativeUnrTableRegistrationNext NativeUnrTablePathRanges NativeUnrTablePathCoverage NativeUnrTablePathRepeat
  NativeUnrTableBuildPrefixFlow NativeUnrTableRegistrationInput.
From CppL Require NativeUnrTableStack NativeKernelLinearMembers Syntax.
Local Abbreviation charged := NativeUnrTableStack.charged.
From CppL Require Import NativeUnrTableBuildFactOperands NativeUnrTableBuildFactReturn
  NativeUnrTableBuildEntry NativeUnrTableBuildRemainder NativeUnrTablePathConvertText NativeUnrTableRegistrationBound.
From CppL Require Import NativeUnrTableBuildNormalPair NativeUnrTablePathGuard NativeUnrTablePathReturn.
From CppL Require NativeUnrBufferStack.
Local Abbreviation actual_plan i := (turn (actual i)).
From CppL Require Import NativeUnrTableBuildTruthTests NativeUnrTableBuildNormalCompare NativeUnrTableBuildFactCompare
  NativeUnrTableBuildNormalized NativeUnrTableBuildDiffer NativeUnrTableBuildQuotient
  NativeUnrTableTree NativeUnrTablePathEqualityCall.
From CppL Require NativeKernelLiteral.
Local Abbreviation box f := (expression_pointer f).
Local Abbreviation eq_frames n K := (NativeUnrTableBuildFactOperands.equality_frame n K).

Definition truth_post ds limits G St t holds :=
  NativeKernelLinear.eventually (fun j => Linear.truth (signature_of ds) (body_of ds) G
    (S (max_term_depth limits)) j St t holds).

Definition truth_at i own a ds limits G r slot gen cq gq xc xg rc rg t :=
  forall sigma h k K M n St term holds extra,
    let cmd := ask_truth a term holds k in let site := (sigma,Running cmd K (State M n)) in
    let first := at_host i sigma own h cmd K in
    owed i -> fit (environment i) -> client_at i first site ->
    NativeKernelLinear.builder_at M a ds limits G r St ->
    builder_links a M slot gen cq gq xc xg rc rg ->
    accounted St -> cache_room extra St -> (Z.of_nat (extra + 3) <= 3 * 2 ^ 63)%Z ->
    fetch M term = Some (enc_of_term t) -> root term <> a -> NativeKernelTrees.term_fits t ->
    completed_unit i own site first k K M n a ds limits G r
      (truth_post ds limits G St t holds) slot gen cq gq xc xg rc rg.

Lemma links_below : forall a M slot gen cq gq xc xg rc rg n cl,
  builder_links a ((n,cl)::M) slot gen cq gq xc xg rc rg -> a < n ->
  builder_links a M slot gen cq gq xc xg rc rg.
Proof.
  intros * (D & m & vt & B & tree & X & mx & xt & C & mc & ct & Links) Earlier.
  exists D,m,vt,B,tree,X,mx,xt,C,mc,ct.
  unfold variable_link,cache_link,range_link in *.
  setoid_rewrite NativeCxxLogic.fetch_there in Links;[exact Links|..];cbn;lia.
Qed.

Definition at_truth_with (hold : Prop -> Prop) i first own M n a k K ds limits G r St slot gen cq gq xc xg rc rg :=
  exists tau live q f lhs d rhs j source term t holds ret events,
    let H := truth_store (eq_store M n q 1 false) f lhs d rhs j source in
    let J := truth_stack (Caller k::K) n f d j in let test := ask_truth a term holds ret in
    walk NativeUnrBufferEndpoint.point event non_table_step first events (at_host i tau own live test J) /\
    client_at i (at_host i tau own live test J) (tau,Running test J (State H (S (S j)))) /\
    a < n /\ S n < f /\ f < d /\ d < j /\
    NativeKernelLinear.builder_at H a ds limits G r St /\ hold (builder_links a H slot gen cq gq xc xg rc rg) /\
    fetch H term = Some (enc_of_term t) /\ root term <> a /\ NativeKernelTrees.term_fits t /\ truth_return ret.

Definition at_truth := at_truth_with (fun P => P).

Definition truth_site i first own M n a k K ds limits G r St slot gen cq gq xc xg rc rg :=
  at_truth_with (fun P => builder_links a M slot gen cq gq xc xg rc rg -> P)
    i first own M n a k K ds limits G r St slot gen cq gq xc xg rc rg.

Lemma truth_site_links : forall i first own M n a k K ds limits G r St slot gen cq gq xc xg rc rg,
  builder_links a M slot gen cq gq xc xg rc rg ->
  truth_site i first own M n a k K ds limits G r St slot gen cq gq xc xg rc rg ->
  at_truth i first own M n a k K ds limits G r St slot gen cq gq xc xg rc rg.
Proof.
  intros * Links (tau & live & q & f & lhs & d & rhs & j & source & term & t & holds & ret & events &
    Walk & Here & Early & Before & Later & End & Model & Keep & Rest).
  exists tau,live,q,f,lhs,d,rhs,j,source,term,t,holds,ret,events. do 7 (split;[assumption|]).
  exact (conj (Keep Links) Rest).
Qed.

Lemma truth_position_from_source : forall i sigma own h k K M n refute a p ds limits G r St x y
    slot gen cq gq xc xg rc rg extra q hist tau held f d lhs rhs j source term t holds ret,
  let c := proposition_call refute a p k in let site := (sigma,Running c K (State M n)) in
  let first := at_host i sigma own h c K in let P := Syntax.PEq (Syntax.TInt 1 false) x y in
  let N := eq_store M n q 1 false in
  let L := normal_slot f lhs N in let F := Automatic f :: eq_frames n (Caller k::K) in
  let cmd := boolean_rhs refute a p n f (RVal (normalized rhs)) in
  let target := (tau,Running cmd F (State L d)) in let last := at_host i tau own held cmd F in
  let H := truth_store N f lhs d rhs j source in let J := truth_stack (Caller k::K) n f d j in
  let test := ask_truth a term holds ret in
  owed i -> fit (environment i) -> client_at i first site ->
  NativeKernelLinear.builder_at M a ds limits G r St ->
  fetch M p = Some (enc_of_prop P) -> root p <> a -> NativeKernelTrees.prop_fits P ->
  a < n -> S n < f -> f < d -> d < j ->
  followed first hist last -> through_call i site (table_reply i (actual_plan i)) hist target ->
  client_at i last target -> fetch H term = Some (enc_of_term t) -> root term <> a ->
  NativeKernelTrees.term_fits t -> truth_return ret ->
  passage (actual i) [] (snd target) (Running test J (State H (S (S j)))) ->
  truth_at i own a ds limits G r slot gen cq gq xc xg rc rg t ->
  (builder_links a M slot gen cq gq xc xg rc rg -> accounted St -> cache_room extra St -> (Z.of_nat (extra + 3) <= 3 * 2 ^ 63)%Z ->
  completed_unit i own site first k K M n a ds limits G r
     (proposition_post refute ds limits G St P) slot gen cq gq xc xg rc rg) /\
  (forall events, walk NativeUnrBufferEndpoint.point event non_table_step first events last ->
    truth_site i first own M n a k K ds limits G r St slot gen cq gq xc xg rc rg).
Proof.
  intros * Ow Fit At Builder Input Away Size Earlier Early Later Time
    Walk Run Last Read Off Fits Result Text Truth.
  destruct (client_progress i site hist (actual_plan i) tau own held cmd F L d
    (fun _ => test) J (State H (S (S j))) (Normal (RVal VUnit)) [] Run Last Text)
    as (es & out & live & Cost & Paid & Step & End & Here).
  pose proof (follow_part _ _ _ _ _ _ Walk (physical_client _ _ _ Step) (eq_trans Paid (eq_sym Cost))) as Whole.
  assert (Model : NativeKernelLinear.builder_at H a ds limits G r St).
  { unfold H,truth_store,eq_memory,normalized_pair,normal_slot,N,eq_store.
    do 5 (apply builder_above;[|lia]). exact Builder. }
  assert (Current : builder_links a M slot gen cq gq xc xg rc rg -> builder_links a H slot gen cq gq xc xg rc rg).
  { intros Links. unfold H,truth_store,eq_memory,normalized_pair,normal_slot,N,eq_store.
    do 5 (apply links_above;[|lia]). exact Links. }
  split.
  2: { intros events Client. exists tau,live,q,f,lhs,d,rhs,j,source,term,t,holds,ret,(events ++ out).
       split;[exact (walks_together _ _ _ Client _ _ Step)|]. split;[exact Here|].
       split;[exact Earlier|]. split;[exact Early|]. split;[exact Later|]. split;[exact Time|].
       split;[exact Model|]. split;[exact Current|].
       exact (conj Read (conj Off (conj Fits Result))). }
  intros Links Acc Room Bound. specialize (Current Links).
  destruct (Truth tau live ret J H (S (S j)) St term holds extra Ow Fit Here Model Current Acc Room Bound Read Off Fits)
    as (plan & qs & picks & top & R & clock & answer & Copy & Path & Seen & _ & (cell & Put) & _ & Unit & Keep).
  set (B := update a cell M).
  assert (Shape : R = truth_store (eq_store B n q 1 false) f lhs d rhs j source).
  { rewrite Put. unfold H,truth_store,eq_memory,normalized_pair,normal_slot,N,eq_store,eq_memory.
    do 5 rewrite update_cons_ne by lia. reflexivity. }
  set (frames := truth_stack [] n f d j).
  set (policy := combine_turns (tau,Running test J (State H (S (S j)))) (actual_plan i) plan).
  eapply (proposition_finish i sigma own h k K M n refute a p ds limits G r St 1 false x y
    policy ((hist ++ es) ++ qs) picks top ret frames R clock answer [] (State B clock) answer);
    [exact Ow|exact At|exact Builder|exact Input|exact Away|exact Size| | |exact Seen| | |].
  - exact (copy_join _ _ _ _ _ _ (followed_copy _ _ _ _ Whole) Copy).
  - eapply join_same;[exact End|exact Path|destruct answer;intros [Lost|Lost];discriminate Lost].
  - destruct answer;cbn [frames truth_stack NativeUnrTableBuildFactOperands.equality_frame snd ends app
      scope_on NativeUnrBufferStack.automatics];right;right;right;now left.
  - rewrite Shape. destruct answer as [v|e].
    + assert (ReturnValue : unit_answer (Normal v)).
      { destruct Unit as [(_ & -> & _)|(err & -> & _)];[now exists true,VUnit|now exists false,err]. }
      destruct ReturnValue as (ok & value & ->). cbn [ends]. rewrite Result. do 5 apply pass_leave. apply resting.
    + do 5 apply pass_drop. apply resting.
  - intro Accept. specialize (Keep Accept). rewrite Shape in Keep.
    unfold truth_store,normalized_pair,normal_slot,eq_store,eq_memory in Keep.
    do 5 (apply links_below in Keep;[|lia]). exact Keep.
Qed.

Lemma truth_position : forall i sigma own h k K M n refute a p ds limits G r St x y
    slot gen cq gq xc xg rc rg extra q hist tau held f d lhs rhs j source term t holds ret,
  let c := proposition_call refute a p k in let site := (sigma,Running c K (State M n)) in
  let first := at_host i sigma own h c K in let P := Syntax.PEq (Syntax.TInt 1 false) x y in
  let N := eq_store M n q 1 false in
  let L := normal_slot f lhs N in let F := Automatic f :: eq_frames n (Caller k::K) in
  let cmd := boolean_rhs refute a p n f (RVal (normalized rhs)) in
  let target := (tau,Running cmd F (State L d)) in let last := at_host i tau own held cmd F in
  let H := truth_store N f lhs d rhs j source in let J := truth_stack (Caller k::K) n f d j in
  let test := ask_truth a term holds ret in
  owed i -> fit (environment i) -> client_at i first site ->
  NativeKernelLinear.builder_at M a ds limits G r St -> builder_links a M slot gen cq gq xc xg rc rg ->
  fetch M p = Some (enc_of_prop P) -> root p <> a -> NativeKernelTrees.prop_fits P ->
  a < n -> S n < f -> f < d -> d < j ->
  followed first hist last -> through_call i site (table_reply i (actual_plan i)) hist target ->
  client_at i last target -> fetch H term = Some (enc_of_term t) -> root term <> a ->
  NativeKernelTrees.term_fits t -> truth_return ret ->
  passage (actual i) [] (snd target) (Running test J (State H (S (S j)))) ->
  truth_at i own a ds limits G r slot gen cq gq xc xg rc rg t ->
  (accounted St -> cache_room extra St -> (Z.of_nat (extra + 3) <= 3 * 2 ^ 63)%Z ->
  completed_unit i own site first k K M n a ds limits G r
     (proposition_post refute ds limits G St P) slot gen cq gq xc xg rc rg) /\
  (forall events, walk NativeUnrBufferEndpoint.point event non_table_step first events last ->
    at_truth i first own M n a k K ds limits G r St slot gen cq gq xc xg rc rg).
Proof.
  intros * Ow Fit At Builder Links Input Away Size Earlier Early Later Time
    Walk Run Last Read Off Fits Result Text Truth.
  destruct (truth_position_from_source i sigma own h k K M n refute a p ds limits G r St x y
    slot gen cq gq xc xg rc rg extra q hist tau held f d lhs rhs j source term t holds ret
    Ow Fit At Builder Input Away Size Earlier Early Later Time Walk Run Last Read Off Fits
    Result Text Truth) as (Finish & Position).
  split;[exact (Finish Links)|]. intros events Path.
  exact (truth_site_links _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Links (Position events Path)).
Qed.

Lemma truth_used : forall i sigma own h k K M n refute a p ds limits G r St x y
    slot gen cq gq xc xg rc rg extra q hist tau held f d lhs rhs j source term t holds ret,
  let c := proposition_call refute a p k in let site := (sigma,Running c K (State M n)) in
  let first := at_host i sigma own h c K in let P := Syntax.PEq (Syntax.TInt 1 false) x y in
  let N := eq_store M n q 1 false in
  let L := normal_slot f lhs N in let F := Automatic f :: eq_frames n (Caller k::K) in
  let cmd := boolean_rhs refute a p n f (RVal (normalized rhs)) in
  let target := (tau,Running cmd F (State L d)) in let last := at_host i tau own held cmd F in
  let H := truth_store N f lhs d rhs j source in let J := truth_stack (Caller k::K) n f d j in
  let test := ask_truth a term holds ret in
  owed i -> fit (environment i) -> client_at i first site ->
  NativeKernelLinear.builder_at M a ds limits G r St -> builder_links a M slot gen cq gq xc xg rc rg ->
  fetch M p = Some (enc_of_prop P) -> root p <> a -> NativeKernelTrees.prop_fits P ->
  accounted St -> cache_room extra St -> (Z.of_nat (extra + 3) <= 3 * 2 ^ 63)%Z ->
  a < n -> S n < f -> f < d -> d < j ->
  followed first hist last -> through_call i site (table_reply i (actual_plan i)) hist target ->
  client_at i last target -> fetch H term = Some (enc_of_term t) -> root term <> a ->
  NativeKernelTrees.term_fits t -> truth_return ret ->
  passage (actual i) [] (snd target) (Running test J (State H (S (S j)))) ->
  truth_at i own a ds limits G r slot gen cq gq xc xg rc rg t ->
  completed_unit i own site first k K M n a ds limits G r
     (proposition_post refute ds limits G St P) slot gen cq gq xc xg rc rg /\
  (forall events, walk NativeUnrBufferEndpoint.point event non_table_step first events last ->
    at_truth i first own M n a k K ds limits G r St slot gen cq gq xc xg rc rg).
Proof.
  intros * Ow Fit At Builder Links Input Away Size Acc Room Bound Earlier Early Later Time
    Walk Run Last Read Off Fits Result Text Truth.
  destruct (truth_position i sigma own h k K M n refute a p ds limits G r St x y
    slot gen cq gq xc xg rc rg extra q hist tau held f d lhs rhs j source term t holds ret
    Ow Fit At Builder Links Input Away Size Earlier Early Later Time Walk Run Last Read Off Fits
    Result Text Truth) as (Finish & Position).
  exact (conj (Finish Acc Room Bound) Position).
Qed.

(* Choosing the next call depends on the normalized terms. The prefix
   bound is used only to establish the result of the entire call. *)
Lemma boolean_position_from_source : forall i sigma own h k K M n refute a p ds limits G r St x y
    slot gen cq gq xc xg rc rg Fs,
  let c := proposition_call refute a p k in let site := (sigma,Running c K (State M n)) in
  let first := at_host i sigma own h c K in let P := Syntax.PEq (Syntax.TInt 1 false) x y in
  (forall t, truth_at i own a ds limits G r slot gen cq gq xc xg rc rg t) ->
  owed i -> fit (environment i) -> client_at i first site ->
  NativeKernelLinear.builder_at M a ds limits G r St ->
  fetch M p = Some (enc_of_prop P) -> root p <> a -> NativeKernelTrees.prop_fits P ->
  (builder_links a M slot gen cq gq xc xg rc rg -> fits_size (List.length Fs) ->
  NativeKernelLinear.eventually (fun j => Linear.facts (signature_of ds) (body_of ds) G
    (S (max_term_depth limits)) j Linear.empty Fs) St ->
  completed_unit i own site first k K M n a ds limits G r
     (proposition_post refute ds limits G St P) slot gen cq gq xc xg rc rg) /\
  (failed_normal i first own k K M n refute a p \/ at_comparison i first own M n refute a p k K x y \/
   truth_site i first own M n a k K ds limits G r St slot gen cq gq xc xg rc rg).
Proof.
  intros * Truth Ow Fit At Builder Input Away Size.
  destruct (normalized_operands i sigma own h k K M n refute a p ds limits G r St x y
    slot gen cq gq xc xg rc rg Ow Fit At Builder Input Away Size)
    as [(Done & Failure)|(cl & hist & tau & held & f & d & lhs & rhs & EqObj & Early & Later & Lhs & Rhs &
        Walk & Run & Last & interval & Before)].
  { split;[intros;exact Done|now left]. }
  pose proof (running_below _ _ _ _ _ _ _ _ At) as Low.
  destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Builder) as (fields & Obj).
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Obj Low) as Older. change (a < n) in Older.
  set (q := equality_part p cl). set (N := eq_store M n q 1 false).
  assert (There : fetch N (at_cell a) = Some (VObj C_Builder fields)).
  { unfold N,eq_store,eq_memory. rewrite !NativeCxxLogic.fetch_there by (cbn;lia). exact Obj. }
  assert (Ready : forall (C : Prop),
    (accounted St -> cache_room (3 * List.length Fs) St ->
     (Z.of_nat (3 * List.length Fs + 3) <= 3 * 2 ^ 63)%Z -> C) ->
    fits_size (List.length Fs) ->
    NativeKernelLinear.eventually (fun j => Linear.facts (signature_of ds) (body_of ds) G
      (S (max_term_depth limits)) j Linear.empty Fs) St -> C).
  { intros C Finish Limit Prefix. destruct (prefix_count _ _ _ _ _ _ Prefix) as (Acc & Room).
    apply (Finish Acc Room). unfold fits_size in Limit. rewrite Nat2Z.inj_add,Nat2Z.inj_mul. lia. }
  assert (Use : forall U V : Prop, ((builder_links a M slot gen cq gq xc xg rc rg -> accounted St -> cache_room (3 * List.length Fs) St ->
       (Z.of_nat (3 * List.length Fs + 3) <= 3 * 2 ^ 63)%Z -> U) /\ (forall events, walk NativeUnrBufferEndpoint.point event
      non_table_step first events (at_host i tau own held
        (boolean_rhs refute a p n f (RVal (normalized rhs))) (Automatic f :: eq_frames n (Caller k::K))) -> V)) ->
      forall A B : Prop,
       (builder_links a M slot gen cq gq xc xg rc rg -> fits_size (List.length Fs) ->
        NativeKernelLinear.eventually (fun j => Linear.facts (signature_of ds) (body_of ds) G
          (S (max_term_depth limits)) j Linear.empty Fs) St -> U) /\ (A \/ B \/ V)).
  { intros U V (Value & Test) A B. split;[intros Links;exact (Ready U (Value Links))|]. right. right. exact (Test interval Before). }
  destruct (NativeKernelLiteral.term_literal_cases rhs) as [(w & s & z & ->)|(NotR & _)].
  - destruct (right_literal (actual i) refute a p n f d lhs w s z N (Caller k::K) fields
      ltac:(lia) Later (proj2 Rhs) There) as (ret & Valid & Text).
    apply Use. eapply (truth_position_from_source i sigma own h k K M n refute a p ds limits G r St x y
      slot gen cq gq xc xg rc rg (3 * List.length Fs) q hist tau held f d lhs (Syntax.Lit w s z)
      (S d) d (box f) lhs (truth_value refute z) ret);
      [exact Ow|exact Fit|exact At|exact Builder|exact Input|exact Away|exact Size|
       exact Older|exact Early|exact Later|lia|exact Walk|exact Run|
       exact Last| |change (f <> a);lia|exact Lhs|exact Valid|exact Text|apply Truth].
    unfold fetch,truth_store,eq_memory,normalized_pair,normal_slot. change (root _) with f.
    do 2 rewrite NativeCxxHeapLogic.lookup_cons_ne by lia.
    rewrite NativeCxxHeapLogic.lookup_cons_eq. reflexivity.
  - destruct (NativeKernelLiteral.term_literal_cases lhs) as [(w & s & z & ->)|(NotL & _)].
    + destruct (left_literal (actual i) refute a p n f d rhs w s z N (Caller k::K) fields
        ltac:(lia) Later (proj2 Lhs) There NotR) as (ret & Valid & Text).
      apply Use. eapply (truth_position_from_source i sigma own h k K M n refute a p ds limits G r St x y
        slot gen cq gq xc xg rc rg (3 * List.length Fs) q hist tau held f d (Syntax.Lit w s z) rhs
        (S (S d)) f (box d) rhs (truth_value refute z) ret);
        [exact Ow|exact Fit|exact At|exact Builder|exact Input|exact Away|exact Size|
         exact Older|exact Early|exact Later|lia|exact Walk|exact Run|
         exact Last| |change (d <> a);lia|exact Rhs|exact Valid|exact Text|apply Truth].
      unfold fetch,truth_store,eq_memory,normalized_pair,normal_slot. change (root _) with d.
      rewrite NativeCxxHeapLogic.lookup_cons_ne by lia.
      rewrite NativeCxxHeapLogic.lookup_cons_eq. reflexivity.
    + destruct (compare_position_from_source i sigma own h k K M n refute a p ds limits G r St x y
        slot gen cq gq xc xg rc rg Fs cl hist tau held f d lhs rhs Ow Fit At Builder
        Input Away Size EqObj Early Later Walk Run Last NotR NotL) as (Done & Compare).
      split;[exact Done|]. right. left. exact (Compare interval Before).
Qed.

Theorem boolean_position : forall i sigma own h k K M n refute a p ds limits G r St x y
    slot gen cq gq xc xg rc rg Fs,
  let c := proposition_call refute a p k in let site := (sigma,Running c K (State M n)) in
  let first := at_host i sigma own h c K in let P := Syntax.PEq (Syntax.TInt 1 false) x y in
  (forall t, truth_at i own a ds limits G r slot gen cq gq xc xg rc rg t) ->
  owed i -> fit (environment i) -> client_at i first site ->
  NativeKernelLinear.builder_at M a ds limits G r St -> builder_links a M slot gen cq gq xc xg rc rg ->
  fetch M p = Some (enc_of_prop P) -> root p <> a -> NativeKernelTrees.prop_fits P ->
  (fits_size (List.length Fs) ->
  NativeKernelLinear.eventually (fun j => Linear.facts (signature_of ds) (body_of ds) G
    (S (max_term_depth limits)) j Linear.empty Fs) St ->
  completed_unit i own site first k K M n a ds limits G r
     (proposition_post refute ds limits G St P) slot gen cq gq xc xg rc rg) /\
  (failed_normal i first own k K M n refute a p \/ at_comparison i first own M n refute a p k K x y \/
   at_truth i first own M n a k K ds limits G r St slot gen cq gq xc xg rc rg).
Proof.
  intros * Truth Ow Fit At Builder Links Input Away Size.
  destruct (boolean_position_from_source i sigma own h k K M n refute a p ds limits G r St x y
    slot gen cq gq xc xg rc rg Fs Truth Ow Fit At Builder Input Away Size) as (Finish & Where).
  split;[exact (Finish Links)|].
  destruct Where as [Fail|[Compare|Test]];[now left|now right;left|right;right].
  exact (truth_site_links _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Links Test).
Qed.

Theorem boolean_equation : forall i sigma own h k K M n refute a p ds limits G r St x y
    slot gen cq gq xc xg rc rg Fs,
  let c := proposition_call refute a p k in let site := (sigma,Running c K (State M n)) in
  let first := at_host i sigma own h c K in let P := Syntax.PEq (Syntax.TInt 1 false) x y in
  (forall t, truth_at i own a ds limits G r slot gen cq gq xc xg rc rg t) ->
  owed i -> fit (environment i) -> client_at i first site ->
  NativeKernelLinear.builder_at M a ds limits G r St -> builder_links a M slot gen cq gq xc xg rc rg ->
  fetch M p = Some (enc_of_prop P) -> root p <> a -> NativeKernelTrees.prop_fits P ->
  fits_size (List.length Fs) ->
  NativeKernelLinear.eventually (fun j => Linear.facts (signature_of ds) (body_of ds) G
    (S (max_term_depth limits)) j Linear.empty Fs) St ->
  completed_unit i own site first k K M n a ds limits G r
     (proposition_post refute ds limits G St P) slot gen cq gq xc xg rc rg /\
  (failed_normal i first own k K M n refute a p \/ at_comparison i first own M n refute a p k K x y \/
   at_truth i first own M n a k K ds limits G r St slot gen cq gq xc xg rc rg).
Proof.
  intros * Truth Ow Fit At Builder Links Input Away Size Limit Prefix.
  destruct (boolean_position i sigma own h k K M n refute a p ds limits G r St x y
    slot gen cq gq xc xg rc rg Fs Truth Ow Fit At Builder Links Input Away Size)
    as (Finish & Position). exact (conj (Finish Limit Prefix) Position).
Qed.
