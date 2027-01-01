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
From CppL Require Import NativeUnrTableBuildFacts NativeUnrTableExecution NativeUnrTablePathOutcome
  NativeUnrTableBuildRequest NativeUnrTableCompared NativeUnrTableBuildStart.
From CppL Require LinearCanonical NativeKernelLinearValues NativeKernelLinearConstraints NativeKernelLinearSystemMain
  NativeKernelLinearSystem.
Local Abbreviation reached i := (reaches drawing reply event count (stepping i)).
Local Abbreviation admitted := NativeKernelLinearSystem.admitted.
Definition system_ok v := Normal (RVal (VExp (RClass C_ArithmeticSystem) (RClass C_CoreError) true v)).

Lemma system_before_leave : forall E M n a cell ds limits G r St ret K,
  let N := (a,cell)::M in
  NativeKernelLinear.builder_at N a ds limits G r St ->
  exists v cl, passage E []
    (Running (final_value a (fun u => Leave (ret u))) (Automatic a::K) (State N n))
    (ends (fun v => Leave (ret (CReturn v))) (Automatic a::K) (State ((a,cl)::M) n) (system_ok v)) /\
    NativeKernelLinearSystemMain.emitted_system (LinearCanonical.canonical_system (NativeKernelLinearSystemMain.system_of St)) v.
Proof.
  intros * Builder.
  destruct (NativeKernelLinearValues.builder_at_parts _ _ _ _ _ _ _ Builder)
    as (g & pc & pl & lv & hints & vt & xt & dt & rt & Get & (Count & _) & _).
  assert (View : fetch N (NativeCxxValue.member (at_cell a) F_system_) =
    Some (enc_system (NativeKernelLinearValues.enc_vars (Linear.svars St) hints)
        (map LinearCanonical.canonical (Linear.scons St)) (map LinearCanonical.canonical_pair (Linear.sdisj St)))).
  { unfold fetch. change (root _) with a. rewrite Get. reflexivity. }
  do 2 eexists. split;[|apply NativeKernelLinearSystemMain.emitted_by_take;exact Count].
  unfold final_value. nested_call. expose_source.
  eapply pass_peek;[exact View|reflexivity|expose_source].
  eapply pass_load;[exact View|reflexivity|reflexivity|expose_source].
  eapply pass_write;
    [exact (NativeCxxHeapLogic.fetch_cell _ _ _ _ Get)|reflexivity|
     unfold assign;cbn [memory root NativeCxxValue.member extend at_cell];
     rewrite Get;unfold N;cbn [update];rewrite Nat.eqb_refl;reflexivity|expose_source].
  step_control. expose_source. apply resting.
Qed.

Lemma take_system : forall E M n a cell ds limits G r St ret K,
  let N := (a,cell)::M in
  NativeKernelLinear.builder_at N a ds limits G r St ->
  exists v, passage E []
    (Running (final_value a (fun u => Leave (ret u))) (Automatic a::K) (State N n))
    (ends (fun v => ret (CReturn v)) K (State M n) (system_ok v)) /\
    NativeKernelLinearSystemMain.emitted_system (LinearCanonical.canonical_system (NativeKernelLinearSystemMain.system_of St)) v.
Proof.
  intros * Builder.
  destruct (system_before_leave E M n a cell ds limits G r St ret K Builder) as (v & cl & Move & Object).
  exists v. split;[|exact Object].
  eapply (passage_join E [] _ _ [] _ Move). apply pass_leave. apply resting.
Qed.

Definition result_for (obj : Certificate.system -> NativeCxxValue.value -> Prop) ds limits G Fs P (result : ending rv) :=
  match result with
  | Normal v =>
      (exists s b, result = system_ok b /\ obj (LinearCanonical.canonical_system s) b /\
         system_fits (LinearCanonical.canonical_system s) /\
         NativeKernelLinear.eventually (fun j => Linear.arithmetic_system_at
           (signature_of ds) (body_of ds) G (S (max_term_depth limits)) j Fs P) s) \/
      (exists err, v = RVal (VExp (RClass C_ArithmeticSystem) (RClass C_CoreError) false err) /\ core_error err)
  | Thrown e => NativeCxxLogic.only_allocation e
  end.

Definition system_result := result_for system_object.
Definition emitted_result := result_for NativeKernelLinearSystemMain.emitted_system.

Lemma output_result : forall ds limits G Fs P answer,
  emitted_result ds limits G Fs P answer -> system_result ds limits G Fs P answer.
Proof.
  intros * Good. destruct answer;[|exact Good].
  destruct Good as [(s & w & Eq & [Obj _] & Rest)|Error];[|now right].
  left. exists s,w. exact (conj Eq (conj Obj Rest)).
Qed.

(* An early refusal works for any facts. In particular PFalse
   cannot reach a successful conversion in Linear.fact. *)
Lemma refusal_result : forall ds limits G Fs P answer,
  (forall facts, system_result ds limits G facts P answer) ->
  emitted_result ds limits G Fs P answer.
Proof.
  intros * Good. destruct answer;[|exact (Good Fs)].
  destruct (Good [Syntax.PFalse]) as [(s & w & _ & _ & _ & j & Later)|Error];[|now right].
  specialize (Later j (le_n j)). discriminate.
Qed.

Definition builder_exit_for obj i origin first own ret K M a ds limits G Fs P :=
  exists plan full picks held d answer,
    let k := fun v => ret (CReturn v) in
    let final := response_point (actual i) picks own held k K answer 0 in
    let target := (picks,ends k K (State M d) answer) in
    copy_walk (actual i) first full final /\ through_call i origin (table_reply i plan) full target /\
    client_at i final target /\ charged (actual i) answer (requests full) /\ a < d /\
    result_for obj ds limits G Fs P answer.

Definition builder_exit := builder_exit_for system_object.
Definition emitted_exit := builder_exit_for NativeKernelLinearSystemMain.emitted_system.

Lemma answer_request : forall i origin first own ret K M a ds limits G Fs P env places
    base pre sigma h k cell n cmd r post,
  let N := (a,cell)::M in let F := Automatic a::K in
  let site := (sigma,Running cmd F (State N n)) in let here := at_host i sigma own h cmd F in
  a < n ->
  builder_answer a env places (fun u => Leave (ret u)) k ->
  copy_walk (actual i) first pre here -> through_call i origin (table_reply i base) pre site ->
  completed_unit i own site here k F N n a ds limits G r post 1 0 0 0 2 0 3 0 ->
  emitted_exit i origin first own ret K M a ds limits G Fs P \/
  exists plan full picks held cl d St,
    let R := (a,cl)::M in let next := request_done a env places (fun u => Leave (ret u)) in
    let final := at_host i picks own held next F in
    let target := (picks,Running next F (State R d)) in
    copy_walk (actual i) first full final /\ through_call i origin (table_reply i plan) full target /\
    client_at i final target /\ a < d /\ NativeKernelLinear.builder_at R a ds limits G r St /\
    builder_links a R 1 0 0 0 2 0 3 0 /\ post St.
Proof.
  intros * Early (Yes & No) Prefix Begin
    (turns & hist & tau & live & L & f & result & Copy & Run & Seen & Paid & (cl & Changed) & Later & Out & Kept).
  set (R := (a,cl)::M).
  assert (Shape : L = R) by (rewrite Changed;unfold N;cbn [update];rewrite Nat.eqb_refl;reflexivity).
  rewrite Shape in Run, Seen, Out, Kept.
  set (policy := combine_turns site base turns).
  set (history := pre ++ hist).
  pose proof (copy_join _ _ _ _ _ _ Prefix Copy) as All.
  pose proof (join_same _ _ _ _ _ _ _ _ Begin Run
    ltac:(destruct result;intros [Lost|Lost];discriminate Lost)) as Joined.
  change (through_call i origin (table_reply i policy) history (tau,ends k F (State R f) result)) in Joined.
  set (exit := fun v => ret (CReturn v)).
  destruct result as [v|e].
  2: { left. destruct Out as (Alloc & _).
    assert (Drop : passage (actual i) [] (ends k F (State R f) (Thrown e))
      (ends exit K (State M f) (Thrown e))) by (apply pass_drop;apply resting).
    destruct (response_progress i origin history policy tau own live k F R f (Thrown e)
      exit K (State M f) (Thrown e) [] Joined Seen Drop)
      as (es & events & saved & Cost & Price & Move & Done & Ready).
    exists policy,(history ++ es),tau,saved,f,(Thrown e).
    split.
    - eapply copy_join;[exact All|]. apply followed_copy. exists events.
      exact (conj (physical_client _ _ _ Move) (eq_trans Price (eq_sym Cost))).
    - split;[exact Done|]. split;[exact Ready|]. split;[|split;[lia|exact Alloc]].
      intros err Eq Failure. destruct (Paid err Eq Failure) as (c & j & ns & In & Fail).
      exists c,j,ns. split;[|exact Fail]. unfold history,requests. rewrite !flat_map_app.
      apply in_or_app. left. apply in_or_app. now right. }
  destruct Out as [(St & -> & Builder & Post)|(err & -> & Error & Level)].
  - right. destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Builder) as (obj & Read).
    set (next := request_done a env places (fun u => Leave (ret u))).
    destruct (response_progress i origin history policy tau own live k F R f (Normal (accepted VUnit))
      (fun _ => next) F (State R (S f)) (Normal (RVal VUnit)) [] Joined Seen (Yes _ _ _ _ _ _ Read))
      as (es & events & held & Cost & Price & Move & Done & Ready).
    exists policy,(history ++ es),tau,held,cl,(S f),St.
    split.
    + eapply copy_join;[exact All|]. apply followed_copy. exists events.
      exact (conj (physical_client _ _ _ Move) (eq_trans Price (eq_sym Cost))).
    + split;[exact Done|]. split;[exact Ready|]. split;[lia|]. exact (conj Builder (conj (Kept eq_refl) Post)).
  - left. set (d := after err (S f)). set (answer := translation_failure (actual i) f err).
    assert (Stop : passage (actual i) (copy_request err (S f)) (Running (k (rejected err)) F (State R f))
      (ends exit K (State M d) answer)).
    { rewrite <- (app_nil_r (copy_request err (S f))).
      eapply passage_join;[exact (No _ _ _ _ _ Error)|].
      unfold answer. destruct (translation_failure _ _ _);[apply pass_leave|apply pass_drop];apply resting. }
    destruct (response_progress i origin history policy tau own live k F R f (Normal (rejected err))
      exit K (State M d) answer (copy_request err (S f)) Joined Seen Stop)
      as (es & events & held & Cost & Price & Move & Done & Ready).
    exists policy,(history ++ es),tau,held,d,answer.
    split.
    + eapply copy_join;[exact All|]. apply followed_copy. exists events.
      exact (conj (physical_client _ _ _ Move) (eq_trans Price (eq_sym Cost))).
    + split;[exact Done|]. split;[exact Ready|].
      assert (Time : a < d) by (unfold d,after;destruct (owns_storage err);lia).
      unfold answer,translation_failure. destruct (refusal (actual i) err (S f)) eqn:Serve.
      * destruct (copied_error_charge _ history _ _ _ _ Serve Cost) as (Charge & Only).
        exact (conj Charge (conj Time Only)).
      * split;[intros e Bad;discriminate Bad|]. split;[exact Time|].
        right. exists err. now split.
Qed.

Lemma builder_choice : forall M a goal Fs P places j k,
  let cmd := builder_request a goal places k in
  fetch M goal = Some (enc_of_prop P) -> root goal < a ->
  NativeKernelTrees.prop_fits P -> admitted P ->
  every NativeKernelTrees.prop_fits Fs -> every admitted Fs ->
  j + List.length places = List.length Fs ->
  (forall l p Q, nth_error places l = Some p -> nth_error Fs (j+l) = Some Q ->
    root p < a /\ fetch M p = Some (enc_of_prop Q)) ->
  exists refute p Q,
    cmd = proposition_call refute a p k /\ fetch M p = Some (enc_of_prop Q) /\ root p < a /\
    NativeKernelTrees.prop_fits Q /\ admitted Q /\
    ((places = [] /\ refute = true /\ Q = P) \/
     (exists tail, places = p::tail /\ refute = false /\ nth_error Fs j = Some Q)).
Proof.
  intros * Goal Earlier Fits Admit Sizes Valid Len Points.
  unfold cmd. destruct places as [|p tail].
  - exists true,goal,P. split;[reflexivity|]. split;[exact Goal|]. split;[exact Earlier|].
    split;[exact Fits|]. split;[exact Admit|]. left. now repeat split.
  - assert (Bound : j < List.length Fs) by (cbn [List.length] in Len;lia).
    destruct (nth_error Fs j) as [Q|] eqn:Nth;[|apply nth_error_None in Nth;lia].
    destruct (Points 0 p Q eq_refl ltac:(now rewrite Nat.add_0_r)) as (Off & Read).
    exists false,p,Q. split;[reflexivity|]. split;[exact Read|]. split;[exact Off|].
    split;[exact (every_nth _ _ _ _ _ Sizes Nth)|]. split;[exact (every_nth _ _ _ _ _ Valid Nth)|].
    right. exists tail. now repeat split.
Qed.

Lemma fact_tail : forall a M (cl : cell) j p tail (Fs : list Syntax.prop),
  j + List.length (p::tail) = List.length Fs ->
  (forall l q Q, nth_error (p::tail) l = Some q -> nth_error Fs (j+l) = Some Q ->
      root q < a /\ fetch M q = Some (enc_of_prop Q)) ->
  (forall l q T, nth_error tail l = Some q -> nth_error Fs (S j+l) = Some T ->
      root q < a /\ fetch M q = Some (enc_of_prop T)) /\
  (forall q rest, tail = q::rest -> exists fs, fetch ((a,cl)::M) q = Some (VObj C_Proposition fs)).
Proof.
  intros * Len Points.
  assert (LaterPoints : forall l q T, nth_error tail l = Some q -> nth_error Fs (S j+l) = Some T ->
     root q < a /\ fetch M q = Some (enc_of_prop T)).
  { intros l q T Place PropAt. apply (Points (S l) q T Place).
    replace (j + S l) with (S j + l) by lia. exact PropAt. }
  split;[exact LaterPoints|]. cbn [List.length] in Len.
  intros q rest EqTail.
  assert (Bound : S j < List.length Fs) by (rewrite EqTail in Len;cbn [List.length] in Len;lia).
  destruct (nth_error Fs (S j)) as [T|] eqn:Place;[|apply nth_error_None in Place;lia].
  destruct (LaterPoints 0 q T ltac:(now rewrite EqTail) ltac:(now rewrite Nat.add_0_r)) as (Off' & Read').
  rewrite NativeCxxLogic.fetch_there by lia. eexists. exact Read'.
Qed.

Lemma builder_calls : forall i origin first own ret K M a pc pl ps goal facts ds limits G Fs P,
  let env := in_builder pc pl ps goal facts a in let F := Automatic a::K in
  let leave := fun u => Leave (ret u) in
  owed i -> fit (environment i) ->
  fetch M goal = Some (enc_of_prop P) -> root goal < a ->
  NativeKernelTrees.prop_fits P -> admitted P ->
  fits_size (List.length Fs) -> every NativeKernelTrees.prop_fits Fs -> every admitted Fs ->
  forall fuel places j base pre sigma h k cell n r St,
    let N := (a,cell)::M in let cmd := builder_request a goal places k in
    let site := (sigma,Running cmd F (State N n)) in let here := at_host i sigma own h cmd F in
    List.length places < fuel -> j + List.length places = List.length Fs ->
    (forall l p Q, nth_error places l = Some p -> nth_error Fs (j+l) = Some Q ->
      root p < a /\ fetch M p = Some (enc_of_prop Q)) ->
    a < n -> builder_answer a env places leave k ->
    copy_walk (actual i) first pre here -> through_call i origin (table_reply i base) pre site ->
    client_at i here site -> NativeKernelLinear.builder_at N a ds limits G r St ->
    builder_links a N 1 0 0 0 2 0 3 0 ->
    NativeKernelLinear.eventually (fun l => Linear.facts (signature_of ds) (body_of ds) G
      (S (max_term_depth limits)) l Linear.empty (firstn j Fs)) St ->
    emitted_exit i origin first own ret K M a ds limits G Fs P.
Proof.
  intros * Ow Fit Goal Earlier Fits Admit Limit Sizes Valid.
  induction fuel as [|fuel IH];intros places j base pre sigma h k cell n r St N cmd site here
    More Len Points Old Reply Copy Begin At Builder Links Prefix;[lia|].
  destruct (builder_choice M a goal Fs P places j k Goal Earlier Fits Admit Sizes Valid Len Points)
    as (refute & p & Q & Eq & Read & Off & Size & Ok & Which).
  change (cmd = proposition_call refute a p k) in Eq.
  assert (Now : fetch N p = Some (enc_of_prop Q)).
  { unfold N. rewrite NativeCxxLogic.fetch_there by lia. exact Read. }
  assert (Short : fits_size (List.length (firstn j Fs))).
  { unfold fits_size in *. rewrite firstn_length. lia. }
  assert (Next : completed_unit i own site here k F N n a ds limits G r
     (proposition_post refute ds limits G St Q) 1 0 0 0 2 0 3 0).
  { unfold site,here in At |- *. rewrite Eq in At |- *.
    exact (proposition_invoked i sigma own h k F N n refute a p ds limits G r St Q
       1 0 0 0 2 0 3 0 (firstn j Fs) Ow Fit At Builder Links Now ltac:(lia) Size Ok Short Prefix). }
  destruct (answer_request i origin first own ret K M a ds limits G Fs P env places
    base pre sigma h k cell n cmd r _ Old Reply Copy Begin Next)
    as [Done|(plan & full & picks & held & cl & d & U & Walk & Run & Seen & Time & Model & Kept & Post)];
    [exact Done|].
  set (R := (a,cl)::M).
  destruct Which as [(-> & -> & ->)|(tail & -> & -> & Nth)].
  - destruct (take_system (actual i) M d a cl ds limits G r U ret K Model)
      as (v & Text & Object).
    set (exit := fun w => ret (CReturn w)).
    destruct (client_progress i origin full plan picks own held (final_value a leave) F R d exit K
      (State M d) (system_ok v) [] Run Seen Text)
      as (es & out & live & Cost & Price & Move & Done & Here).
    exists plan,(full ++ es),picks,live,d,(system_ok v).
    split.
    + eapply copy_join;[exact Walk|]. apply followed_copy. exists out.
      exact (conj (physical_client _ _ _ Move) (eq_trans Price (eq_sym Cost))).
    + split;[exact Done|]. split;[exact Here|]. split;[intros e Bad;discriminate Bad|].
      split;[exact Time|]. left. exists (NativeKernelLinearSystemMain.system_of U),v.
      split;[reflexivity|]. split;[exact Object|].
      split;[apply NativeKernelLinearSystemMain.take_fits;
        exact (NativeKernelLinearConstraints.builder_state_fits _ _ _ _ _ _ _ Model)|].
      eapply (NativeKernelLinearSystemMain.eventually_system _ _ _ _ _ _ St U);[|exact Post].
      rewrite length_map. replace (List.length Fs) with j by (cbn [List.length] in Len;lia). exact Prefix.
  - destruct (fact_tail a M cl j p tail Fs Len Points) as (LaterPoints & Typed).
    cbn [List.length] in More,Len.
    destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Model) as (fields & Obj).
    destruct (builder_turn (actual i) pc pl ps goal facts a tail leave F R d fields Obj Typed)
      as (cb & Text & Reply').
    set (next := builder_request a goal tail cb).
    destruct (client_progress i origin full plan picks own held (visit_facts arithmetic_kind env tail leave)
      F R d (fun _ => next) F (State R d) (Normal (RVal VUnit)) [] Run Seen Text)
      as (es & out & live & Cost & Price & Move & Done & Here).
    eapply (IH tail (S j) plan (full ++ es) picks live cb cl d r U);
      [lia|lia|exact LaterPoints|exact Time|exact Reply'| |exact Done|exact Here|exact Model|exact Kept|].
    + eapply copy_join;[exact Walk|]. apply followed_copy. exists out.
      exact (conj (physical_client _ _ _ Move) (eq_trans Price (eq_sym Cost))).
    + exact (NativeKernelLinearSystemMain.eventually_facts_step _ _ _ _ _ _ _ _ _ Prefix Post Nth).
Qed.

Theorem builder_invoked : forall i init old sigma own h ret K M c pc pl ps goal facts
    q first count ds L G sp before Fs rest v t P,
  let run := declaring_builder pc pl ps goal facts arithmetic_kind None (after_builder arithmetic_kind) ret in
  let start := (sigma,Running run K (State M c)) in
  let initial := at_host i sigma own h run K in
  ready i -> owed i -> fit (environment i) -> reached i old (begun i init) start ->
  client_at i initial start ->
  NativeKernelInterface.context_at M (RLoc pc) ds -> limits_at M (RLoc pl) L -> locals_at M (RLoc ps) G ->
  fetch M ps = Some (VSpan q first count) ->
  fetch M facts = Some (VSpan sp (List.length before) (List.length Fs)) ->
  NativeKernelLinearSystemMain.fact_origin M sp v ->
  NativeKernelLinearSystemMain.fact_window True sp v t before (map enc_of_prop Fs) rest ->
  fetch M goal = Some (enc_of_prop P) ->
  NativeKernelTrees.prop_fits P -> admitted P ->
  fits_size (List.length Fs) -> every NativeKernelTrees.prop_fits Fs -> every admitted Fs ->
  exists policy full tau held d result,
    let k := fun v => ret (CReturn v) in
    let finish := (tau,ends k K (State M d) result) in
    let final := response_point (actual i) tau own held k K result 0 in
    c <= d /\ emitted_result ds L G Fs P result /\
    charged (actual i) result (requests full) /\
    resumed_execution i init old start initial policy full tau own held k K M d result /\
    through_call i start (table_reply i policy) full finish /\ client_at i final finish.
Proof.
  intros * Ready Ow Fit Past Client Context Limits Locals Span Read Origin Window
    Goal Fits Admit Limit Sizes Valid.
  set (base := actual_plan i).
  destruct (dispatch_builder i init old base sigma own h ret K M c pc pl ps goal facts
    q first count ds L G sp before Fs rest v t Ready Ow Fit Past Client Context Limits Locals Span
    Read Origin Window)
    as (Builder & Links & places & k & es & live & Len & Points & Reply &
      (out & pi & Walk & _ & _ & Cost & Cause & _) & Begin & Here & _).
  set (a := S (S (S (S c)))).
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Goal (running_below _ _ _ _ _ _ _ _ Client)) as Early.
  destruct (builder_calls i start initial own ret K M a pc pl ps goal facts ds L G Fs P
    Ow Fit Goal ltac:(unfold a;lia) Fits Admit Limit Sizes Valid
    (S (List.length places)) places 0 base es sigma live k (Cell 0 (empty_builder pc pl q first count))
    (S a) fuel_bound Linear.empty (Nat.lt_succ_diag_r _) Len
    (fun j p Q Nth Value => proj2 (Points j p Q Nth Value))
    (Nat.lt_succ_diag_r _) Reply (ex_intro _ out (conj Walk (conj Cost Cause))) Begin Here Builder Links
    ltac:(exists 0;intros;reflexivity))
    as (policy & full & tau & held & d & result & Copy & Run & Seen & Paid & Time & Result).
  exists policy,full,tau,held,d,result.
  split;[unfold a in Time;lia|]. split;[exact Result|]. split;[exact Paid|]. split;[|exact (conj Run Seen)].
  exact (resume_copy _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ready Ow Fit Past Copy Run Seen Paid).
Qed.
