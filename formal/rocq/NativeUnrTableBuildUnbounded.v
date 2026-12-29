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
From CppL Require Import NativeUnrTableBuildTruthCall NativeUnrTableRegistrationConstrain.
From CppL Require NativeKernelCheckRefinement NativeKernelSizes.
Local Opaque NativeCxxInteger.convert.
From CppL Require Import NativeUnrTableBuildTruthEntry NativeUnrTableIndexGuard NativeUnrTableBuildBoundsReturn.

From CppL Require Import NativeUnrTableBuildSameSign NativeUnrTableBuildLiteral
  NativeUnrTableBuildContinue NativeUnrTableBuildOperands NativeUnrTableBuildResult
  NativeUnrTableStaticProductEntry NativeUnrTableCompared NativeUnrTableSubtractResult.
From CppL Require NativeKernelSubtractDiagnostic.
From CppL Require NativeKernelLinearOperands NativeKernelLinearConstraints.

Definition fit_call (ranges : bool) a p k :=
  if ranges then product_start a p k else Invoke 444 [RLoc (at_cell a);RLoc p] k.
Definition fit_callback (ranges : bool) a p pos :=
  if ranges then match pos with LeftValue => receive_lhs a p | RightValue f _ _ => receive_rhs a p f end
  else at_value pos (at_cell a) p.

Lemma fit_reads : forall i u sigma own ranges M n a p o w s x y k K fields,
  (ranges = true -> o = Syntax.MulFits) ->
  NativeCxxLogic.below n M ->
  fetch M (at_cell a) = Some (VObj C_Builder fields) ->
  fetch M p = Some (NativeKernelLinear.enc_prim o w s [x;y]) ->
  exists cl,
    fetch M (NativeCxxValue.member p F_type) = Some (type_value w s) /\
    fetch M (value_argument p cl 0) = Some (enc_of_term x) /\
    fetch M (value_argument p cl 1) = Some (enc_of_term y) /\
    reads_to i u sigma own (fit_call ranges a p k) K (State M n)
      (value_call (at_cell a) p cl 0 (fit_callback ranges a p LeftValue)) (Caller k::K) (State M (S n)) /\
    forall lhs z, reads_to i u sigma own (fit_callback ranges a p LeftValue (successful lhs z))
      (Caller k::K) (State M n)
      (value_call (at_cell a) p cl 1 (fit_callback ranges a p (RightValue n lhs z))) (result_stack n k K)
      (State (held_sub n lhs z M) (S (S n))).
Proof.
  intros * Mul Low Builder Prim.
  destruct (operand_entries i u sigma own M n (at_cell a) p o w s x y k K fields Builder Prim)
    as (cl & Get & Ty & Left & Right & Start & Next).
  exists cl. split;[exact Ty|]. split;[exact Left|]. split;[exact Right|].
  destruct ranges;[|exact (conj Start Next)]. specialize (Mul eq_refl). subst o.
  assert (Live : current p cl = true).
  { unfold fetch in Prim. rewrite Get in Prim. destruct (current p cl);[reflexivity|discriminate Prim]. }
  split.
  - apply reads_client. exact (first_operand_call _ M n a p fields cl w s x y k K Get Live Builder Prim).
  - intros lhs z. apply reads_client.
    exact (second_operand_call _ M n a p fields cl w s x y (Caller k::K) lhs z Low Get Live Builder Prim).
Qed.

Lemma value_operand : forall M n a ds limits G r St t w s slot gen cq gq xc xg rc rg N f rs z,
  value_state (NativeKernelLinearMembers.value_good ds limits G St t w s)
    M n a ds limits G r St slot gen cq gq xc xg rc rg N f (Normal (successful rs z)) ->
  received_terms rs z /\ Syntax.int_ty_ok w s = true /\ exists U e,
    NativeKernelLinear.eventually (fun l => Linear.value (signature_of ds) (body_of ds) G
      (S (max_term_depth limits)) l St t w s) (U,e) /\
    NativeKernelLinear.builder_at N a ds limits G r U /\ accounted U /\ value_growth 1 St U /\
    builder_links a N slot gen cq gq xc xg rc rg.
Proof.
  intros * Post. split;[exact (proj1 (received_expression _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Post))|].
  destruct Post as (_ & _ & _ & [(err & Bad & _)|[(err & Bad)|Good]]);try discriminate Bad.
  destruct Good as (vs & u & full & dc & fresh & U & D & m & vt & B & tree & X & mx & xt & C & mc & ct &
     _ & _ & _ & _ & _ & (Ok & rows & j & e & _ & _ & _ & _ & Model) & Builder & Acc & Growth & Links).
  split;[exact Ok|]. exists U,e. split;[exact Model|]. split;[exact Builder|]. split;[exact Acc|].
  split;[exact Growth|]. exists D,m,vt,B,tree,X,mx,xt,C,mc,ct. exact Links.
Qed.

Definition fit_failed ranges i own origin first k K M a p :=
  exists plan hist tau held R pos f prior,
    let cb := fit_callback ranges a p pos in let F := value_frames pos k K in
    let dest := (tau,ends cb F (State (value_locals pos R) f) prior) in
    let final := response_point (actual i) tau own held cb F prior 0 in
    copy_walk (actual i) first hist final /\ through_call i origin (table_reply i plan) hist dest /\
    client_at i final dest /\ charged (actual i) prior (requests hist) /\
    NativeKernelLinearMembers.moved a M R /\ (early_value prior \/ exists e, prior = Thrown e).

Theorem fit_pair : forall i sigma own h k K M n ranges a p o ds limits G r St x y w s
    slot gen cq gq xc xg rc rg extra,
  let cmd := fit_call ranges a p k in let site := (sigma,Running cmd K (State M n)) in
  let first := at_host i sigma own h cmd K in
  (ranges = true -> o = Syntax.MulFits) ->
  owed i -> fit (environment i) -> client_at i first site ->
  NativeKernelLinear.builder_at M a ds limits G r St ->
  builder_links a M slot gen cq gq xc xg rc rg ->
  accounted St -> cache_room extra St -> (Z.of_nat (extra + 1) <= 3 * 2 ^ 63)%Z ->
  fetch M p = Some (NativeKernelLinear.enc_prim o w s [x;y]) -> root p <> a ->
  NativeKernelTrees.term_fits x -> NativeKernelTrees.term_fits y -> fits_width w ->
  fit_failed ranges i own site first k K M a p \/
  exists plan hist tau held R l f lhs z rhs v U ex ey,
    let cb := fit_callback ranges a p (RightValue l lhs z) in let F := result_stack l k K in
    let dest := (tau,Running (cb (successful rhs v)) F (State (held_sub l lhs z R) f)) in
    let final := at_host i tau own held (cb (successful rhs v)) F in
    copy_walk (actual i) first hist final /\ through_call i site (table_reply i plan) hist dest /\
    client_at i final dest /\ n < l /\ l < f /\
    NativeKernelLinearMembers.moved a M R /\ NativeKernelLinear.builder_at R a ds limits G r U /\
    builder_links a R slot gen cq gq xc xg rc rg /\ accounted U /\ cache_room (extra + 2) U /\
    Syntax.int_ty_ok w s = true /\ received_terms lhs z /\ received_terms rhs v /\
    NativeKernelLinear.eventually (fun j => NativeKernelLinear.operands ds limits G j St x y w s) (U,(ex,ey)).
Proof.
  intros * Mul Ow Fit At Builder Links Acc Room Bound Prim Away X Y Width.
  pose proof (running_below _ _ _ _ _ _ _ _ At) as Low.
  destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Builder) as (fields & Obj).
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Obj Low) as Early. change (a < n) in Early.
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Prim Low) as Back.
  destruct (fit_reads i (actual_plan i) sigma own ranges M n a p o w s x y k K fields Mul Low Obj Prim)
    as (cl & Ty & Read & _ & Start & _).
  destruct (Start h At) as (pre & out & live & Walk & No & Free & Trace & Here).
  set (cb := fit_callback ranges a p LeftValue).
  set (call := value_call (at_cell a) p cl 0 cb).
  destruct (linked_operand i site first (actual_plan i) pre sigma own live call (Caller k::K) M (S n)
    cb (Caller k::K) M (S n) a (value_argument p cl 0) (NativeCxxValue.member p F_type)
    ds limits G r St x w s slot gen cq gq xc xg rc rg extra Ow Fit
    ltac:(apply followed_copy;exists out;exact (conj Walk (eq_trans Free (eq_sym No))))
    Trace Here (resting _ _) Builder Links Acc Room ltac:(lia) Read Away X Ty Away Width)
    as (plan & history & tau & entry & L & l & res & Copy & Run & Seen & Paid & Post).
  pose proof Post as (Time & Change & _).
  destruct (operand_cases _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Post) as [Bad|(lhs & z & ->)].
  { left. exists plan,history,tau,entry,L,LeftValue,l,res.
    exact (conj Copy (conj Run (conj Seen (conj Paid (conj Change Bad))))). }
  destruct (value_operand _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Post)
    as (Left & Ok & V & ex & Lhs & Model & Good & Growth & Kept).
  destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Model) as (next_fields & New).
  assert (Node : fetch L p = Some (NativeKernelLinear.enc_prim o w s [x;y])).
  { destruct Change as [cell ->]. unfold fetch. rewrite NativeCxxHeapLogic.lookup_update_other by exact Away.
    exact Prim. }
  destruct (fit_reads i plan tau own ranges L l a p o w s x y k K next_fields Mul
    (running_below _ _ _ _ _ _ _ _ Seen) New Node) as (q & TypeOf & _ & View & _ & Second).
  destruct (Second lhs z entry Seen) as (steps & fs & next_host & Advance & No' & Free' & Follow & There).
  set (next_cb := fit_callback ranges a p (RightValue l lhs z)).
  set (next_call := value_call (at_cell a) p q 1 next_cb).
  set (F := result_stack l k K). set (N := held_sub l lhs z L).
  assert (Ext : through_call i site (table_reply i plan) (history ++ steps)
      (tau,Running next_call F (State N (S (S l))))).
  { apply keep_course;[eapply course_app;[exact (proj1 Run)|exact (proj1 Follow)]|].
    intros [Lost|Lost];discriminate Lost. }
  destruct (linked_operand i site first plan (history ++ steps) tau own next_host next_call F N (S (S l))
    next_cb F N (S (S l)) a (value_argument p q 1) (NativeCxxValue.member p F_type)
    ds limits G r V y w s slot gen cq gq xc xg rc rg (extra + 1) Ow Fit
    ltac:(eapply copy_join;[exact Copy|];apply followed_copy;exists fs;exact (conj Advance (eq_trans Free' (eq_sym No'))))
    Ext There (resting _ _) ltac:(apply builder_above;[exact Model|lia]) ltac:(apply links_above;[exact Kept|lia])
    Good (cache_after _ _ _ _ Room Growth) Bound
    ltac:(unfold N,held_sub;rewrite NativeCxxLogic.fetch_there by (cbn;lia);exact View) Away Y
    ltac:(unfold N,held_sub;rewrite NativeCxxLogic.fetch_there by (cbn;lia);exact TypeOf) Away Width)
    as (policy & tail & picks & top & T & f & answer & Whole & Calls & End & Charged & Result).
  pose proof Result as (Later & (cl' & Updated) & _).
  set (R := update a cl' L).
  assert (Shape : T = held_sub l lhs z R).
  { rewrite Updated. unfold N,held_sub. rewrite update_cons_ne by lia. reflexivity. }
  rewrite Shape in End,Calls,Result.
  pose proof (NativeKernelLinearMembers.moved_step a cl' M L Change) as Moved.
  destruct (operand_cases _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Result) as [Bad|(rhs & v & ->)].
  { left. exists policy,tail,picks,top,R,(RightValue l lhs z),f,answer.
    exact (conj Whole (conj Calls (conj End (conj Charged (conj Moved Bad))))). }
  destruct (value_operand _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Result)
    as (Right & _ & U & ey & Rhs & Current & Ready & More & Saved).
  right. exists policy,tail,picks,top,R,l,f,lhs,z,rhs,v,U,ex,ey.
  split;[exact Whole|]. split;[exact Calls|]. split;[exact End|]. split;[lia|]. split;[lia|].
  split;[exact Moved|]. split;[eapply NativeKernelLinearConstraints.builder_at_pop;[exact Current|lia]|].
  split;[eapply links_below;[exact Saved|lia]|]. split;[exact Ready|]. split.
  - replace (extra + 2) with (extra + 1 + 1) by lia.
    exact (cache_after _ _ _ _ (cache_after _ _ _ _ Room Growth) More).
  - split;[exact Ok|]. split;[exact Left|]. split;[exact Right|].
    exact (NativeKernelLinearOperands.operands_both ds limits G St V U x y w s ex ey Lhs Rhs).
Qed.

Definition fit_error ty (result : ending rv) :=
  (exists e, result = Thrown e) \/
  exists err, core_error err /\ result = Normal (RVal (VExp ty (RClass C_CoreError) false err)).

Theorem unbounded_invoked : forall i sigma own h k K M n a p o ds limits G r St x y w s
    slot gen cq gq xc xg rc rg extra,
  let cmd := Invoke 444 [RLoc (at_cell a);RLoc p] k in let site := (sigma,Running cmd K (State M n)) in
  let first := at_host i sigma own h cmd K in
  Linear.is_fits o = true ->
  owed i -> fit (environment i) -> client_at i first site ->
  NativeKernelLinear.builder_at M a ds limits G r St ->
  builder_links a M slot gen cq gq xc xg rc rg ->
  accounted St -> cache_room extra St -> (Z.of_nat (extra + 1) <= 3 * 2 ^ 63)%Z ->
  fetch M p = Some (NativeKernelLinear.enc_prim o w s [x;y]) -> root p <> a ->
  NativeKernelTrees.term_fits x -> NativeKernelTrees.term_fits y -> fits_width w ->
  exists plan hist tau held R f result,
    let dest := (tau,ends k K (State R f) result) in
    let final := response_point (actual i) tau own held k K result 0 in
    copy_walk (actual i) first hist final /\ through_call i site (table_reply i plan) hist dest /\
    client_at i final dest /\ charged (actual i) result (requests hist) /\ NativeKernelLinearMembers.moved a M R /\
    (fit_error (ROpt (RClass C_Expression)) result \/
    exists U ex ey, NativeKernelLinear.builder_at R a ds limits G r U /\
    builder_links a R slot gen cq gq xc xg rc rg /\ accounted U /\ cache_room (extra + 2) U /\
    Syntax.int_ty_ok w s = true /\
    NativeKernelLinear.eventually (fun j => NativeKernelLinear.operands ds limits G j St x y w s) (U,(ex,ey)) /\
    ((result = ub_none /\ o = Syntax.MulFits) \/
     exists rs z, result = some_expression rs z /\ fits_wide z /\ optional_owner (actual i) rs z)).
Proof.
  intros * Op Ow Fit At Builder Links Acc Room Bound Prim Away X Y Width.
  destruct (fit_pair i sigma own h k K M n false a p o ds limits G r St x y w s
    slot gen cq gq xc xg rc rg extra ltac:(discriminate) Ow Fit At Builder Links Acc Room Bound Prim Away X Y Width)
    as [(plan & hist & tau & held & R & pos & f & prior & Walk & Run & Seen & Paid & Move & Error)|
        (plan & hist & tau & held & R & l & f & lhs & z & rhs & v & U & ex & ey & Walk & Run & Seen &
         Early & Late & Move & Model & Kept & Good & Space & Ok & Left & Right & Both)].
  - assert (Failed : (exists v, prior = value_error v /\ core_error v) \/ (exists e, prior = Thrown e)).
    { destruct prior as [rv|e];[left|right;now exists e].
      destruct Error as [(err & -> & Kind)|(e & Bad)];[now exists err|discriminate Bad]. }
    destruct (failed_operand i plan tau own k K R (at_cell a) p pos f prior held site hist Failed Run Seen Paid)
      as (tail & events & top & d & result & Path & Cost & Calls & Back & Charge & Exit).
    exists plan,(hist ++ tail),tau,top,R,d,result. split.
    + eapply copy_join;[exact Walk|]. apply followed_copy. exists events. now split.
    + split;[exact Calls|]. split;[exact Back|]. split;[exact Charge|]. split;[exact Move|]. left.
      destruct Exit as [(err & _ & Kind & _ & ->)|(e & _ & _ & ->)];[|left;now exists e].
      unfold forwarded. destruct (refusal (actual i) err (S f)) as [e|];[left;now exists e|right;now exists err].
  - destruct (received_rows _ _ Left) as (Wide & D & m & L & Low).
    destruct (received_rows _ _ Right) as (Size & H & t & T & Small).
    pose proof (NativeCxxLogic.fetch_root _ _ _ _ Prim (running_below _ _ _ _ _ _ _ _ At)) as Below.
    assert (Read : fetch (held_sub l lhs z R) (NativeCxxValue.member p F_op) =
      Some (VEnum E_PrimOp (Z.of_nat (op_number o)))).
    { assert (Keep : fetch R p = Some (NativeKernelLinear.enc_prim o w s [x;y])).
      { destruct Move as [cl ->]. unfold fetch. rewrite NativeCxxHeapLogic.lookup_update_other by exact Away.
        exact Prim. }
      unfold held_sub. rewrite NativeCxxLogic.fetch_there by (cbn;lia).
      eapply NativeCxxLogic.fetch_member;[exact Keep|reflexivity]. }
    destruct (unbounded_from_values i plan tau own k K R (at_cell a) p l f lhs rhs z v o D m H t
      Op Read L Low T Small Wide Size held Seen)
      as (tail & events & top & d & result & Path & Cost & Calls & Back & Charge & Exit).
    exists plan,(hist ++ tail),tau,top,R,d,result. split.
    + eapply copy_join;[exact Walk|]. apply followed_copy. exists events. now split.
    + split.
      { apply keep_course;[eapply course_app;[exact (proj1 Run)|exact (proj1 Calls)]|].
        destruct result;intros [Lost|Lost];discriminate Lost. }
      split;[exact Back|]. split;[exact (paid_tail _ _ _ _ _ Charge)|]. split;[exact Move|].
      remember (operation_constant o lhs rhs z v) as target eqn:Computed in Exit.
      destruct Exit as [|constant rs Built Fits Owner|constant part msg idx Bad Nonempty|constant part err Raised].
      * right. exists U,ex,ey. split;[exact Model|]. split;[exact Kept|]. split;[exact Good|]. split;[exact Space|].
        split;[exact Ok|]. split;[exact Both|]. left. split;[reflexivity|].
        destruct o;first [discriminate Op|discriminate Computed|reflexivity].
      * right. exists U,ex,ey. split;[exact Model|]. split;[exact Kept|]. split;[exact Good|]. split;[exact Space|].
        split;[exact Ok|]. split;[exact Both|]. right. now exists rs,constant.
      * left. unfold ub_error. destruct (serve (actual i) idx 0 [Text (String.length msg)]) as [e|].
        -- left. now exists e.
        -- right. exists (NativeKernelSubtractDiagnostic.malformed msg). split;[|reflexivity].
           exists 6%Z,msg. split;[lia|reflexivity].
      * left. left. now exists err.
Qed.
