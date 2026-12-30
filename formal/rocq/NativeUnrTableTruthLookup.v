From Stdlib Require Import List String Bool ZArith Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxSemantics
  NativeCxxValue NativeCxxPlatform NativeCxxMachine NativeKernelProgram NativeKernelObjects
  NativeKernelEncoding NativeKernelInterface NativeKernelLinearState NativeKernelOrderedTable
  NativeUnrTarget NativeUnrMachine NativeUnrLibrary NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform
  NativeUnrKernelMembers NativeUnrPlatforms NativeUnrBufferMachine NativeUnrScope
  NativeUnrTableLogic NativeUnrTableSearch NativeUnrTablePickedHost NativeUnrTablePicks NativeUnrTableProjection
  NativeUnrTableClientPath NativeUnrTableRouting NativeUnrTableOrigin NativeUnrTableAlive
  NativeUnrTableReceivers NativeUnrTableOwnership NativeUnrTableRevisit NativeUnrTableBuilderFrame
  NativeUnrTableRowAccess NativeUnrTableSumRequest NativeUnrTableSumCalls NativeUnrTableBufferFrame
  NativeUnrTableSorted NativeUnrTableRequests NativeUnrTableBuildProposition NativeUnrTableBuildEqualityInputs
  NativeUnrTableBuildLinks NativeUnrTableBuildFactOperands NativeUnrTableBuildPrefix NativeUnrTableValueLookup
  NativeUnrTableBuildPrefixKey NativeUnrTableBuildPrefixFlow NativeUnrTableBirth NativeUnrTableCache
  NativeUnrTablePathStep NativeUnrTableRegistrationConstrain NativeUnrTableBuildFacts NativeUnrTableBuildEntry
  NativeUnrTableInput NativeUnrTableAgreement NativeUnrTableStored NativeUnrTableRegistrationInput
  NativeUnrTableCompared NativeUnrTablePathConvertText NativeUnrTableRegistrationBound
  NativeUnrTableBuildRequest NativeUnrTableBuildSystem NativeUnrTableBuildNormalPair
  NativeUnrTableBuildNormalized NativeUnrTableBuildNormalCompare NativeUnrTableBuildTruthTests
  NativeUnrTableBuildTruthCall NativeUnrTableBuildTruth NativeUnrTableBuildTruthEntry NativeUnrTableBuildTruthNegation
  NativeUnrTableBuildTruthComparison NativeUnrTableBuildRepresentable NativeUnrTableBuildTruthDispatch
  NativeUnrTableBuildTruthLiteral NativeUnrTableArguments
  NativeUnrTableRangeSteps NativeUnrTableIndexGuard.
From CppL Require NativeCxxLogic NativeKernelTrees NativeKernelLinear NativeKernelLinearValues
  NativeUnrTableBuilder
  NativeUnrSource NativeUnrRun NativeUnrBufferHost NativeUnrBufferEndpoint NativeUnrTableStack
  NativeUnrBufferSource Linear Syntax.
From CppL Require Import NativeUnrTableCheckRoot NativeUnrTableCheckLifetime NativeUnrTableFirstLookup.
Import BodySteps ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Abbreviation runs := (walk NativeUnrTableRouting.point event NativeUnrTableRouting.stepP).
Local Abbreviation src own h := (NativeUnrBufferMachine.view NativeUnrBufferSource.kernel_anatomy own h).
Local Abbreviation on_client y p := (exists site, snd (A.active (fst (snd y))) = AtClient site p).
Local Abbreviation host_walk := (walk NativeUnrBufferEndpoint.point event non_table_step).
Local Abbreviation cache_field a := (NativeCxxValue.member (at_cell a) F_values_).

Definition truth_rejected (answer : ending rv) :=
  match answer with
  | Normal v => exists err, v = rejected err /\ core_error err
  | Thrown _ => True
  end.

Definition reject_to E k K M f start :=
  exists price d answer, f <= d /\ truth_rejected answer /\
    passage E price start (ends k K (State M d) answer).

Lemma truth_refusal : forall E f err k K M start,
  core_error err ->
  passage E (rejection_cost f err) start
    (ends Return (Caller k::K) (State M (rejection_clock f err)) (rejected_type E f err)) ->
  reject_to E k K M f start.
Proof.
  intros * Error Exit.
  set (d := rejection_clock f err) in *.
  exists (rejection_cost f err),d,(rejected_type E f err).
  split;[unfold d,rejection_clock;destruct (owns_storage err);lia|].
  destruct (rejected_type E f err) as [v|e] eqn:Decision.
  - split.
    + exists err. split;[|exact Error]. unfold rejected_type in Decision.
      destruct (owns_storage err);[destruct (serve E (S f) 0 (copy_needs err))|];congruence.
    + rewrite <- (app_nil_r (rejection_cost f err)). eapply passage_join;[exact Exit|].
      eapply pass_control;[split;[reflexivity|intros;split;[exact I|reflexivity]]|intros;reflexivity|apply resting].
  - split;[exact I|]. rewrite <- (app_nil_r (rejection_cost f err)).
    exact (passage_join _ _ _ _ _ _ Exit (builder_unwind E d e k K M)).
Qed.

(* Between entry and the first call of value, truth only visits
   temporaries. A literal can return directly or impose 1 <= 0. *)
Definition truth_prefix E a ds limits G k K M n start :=
  (exists d, n < d /\ passage E [] start (ends k K (State M d) (Normal (accepted VUnit)))) \/
  (exists ret J L d,
    n < d /\ passage E [] start (Running (impossible_call a ret) J (State L d)) /\
    NativeKernelLinear.builder_at L a ds limits G fuel_bound Linear.empty) \/
  (exists p ty x w s ret J L d,
    n < d /\ passage E [] start (Running (builder_value a p ty ret) J (State L d)) /\
    NativeKernelLinear.builder_at L a ds limits G fuel_bound Linear.empty /\
    fetch L p = Some (enc_of_term x) /\ root p <> a /\ NativeKernelTrees.term_fits x /\
    fetch L ty = Some (type_value w s) /\ root ty <> a /\ fits_width w /\
    forall f result, early_value result -> reject_to E k K M f (ends ret J (State L f) result)).

Definition truth_input E a ds limits G t :=
  forall k K M n p holds,
    let start := Running (ask_truth a p holds k) K (State M n) in
    a < n -> root p < n ->
    NativeKernelLinear.builder_at M a ds limits G fuel_bound Linear.empty ->
    fetch M p = Some (enc_of_term t) -> root p <> a -> NativeKernelTrees.term_fits t ->
    truth_prefix E a ds limits G k K M n start.

Lemma suspended_refusal : forall E f err k K M start,
  core_error err ->
  passage E (rejection_cost f err) start
    (ends Return [] (State M (rejection_clock f err)) (rejected_type E f err)) ->
  reject_to E k K M f (NativeUnrTableStack.suspend k K start).
Proof.
  intros * Error Exit.
  apply (truth_refusal E f err k K M _ Error).
  pose proof (passage_stack E _ _ _ k K Exit) as Raised.
  destruct (rejected_type E f err);exact Raised.
Qed.

Lemma fallback_prefix : forall E a ds limits G t j val,
  enc_of_term t = VObj C_Term [(F_node,VAlt j val)] ->
  has_type (RClass C_Literal) val = false ->
  (has_type (RClass C_Prim) val = false \/
   exists o w s ts, t = Syntax.Prim o w s ts /\
     (Z.eqb (Z.of_nat (op_number o)) 7 && Nat.eqb (List.length ts) 1) = false /\
     compares o ts = false /\ represents o ts = false) ->
  truth_input E a ds limits G t.
Proof.
  intros * Shape NotLiteral Kind.
  intros k K M n p holds start Early Back Builder Input Away Size.
  destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Builder) as (fields & Obj).
  pose proof Input as Get. unfold fetch in Get.
  destruct (lookup (root p) M) as [cl|] eqn:Found;[|discriminate Get].
  destruct (current p cl) eqn:Live;[|discriminate Get].
  set (addr := if has_type (RClass C_Prim) val then Some (prim_part p cl j) else None).
  set (N := prim_heap M n holds addr).
  destruct (fallback_entry E a p holds k K M n t j val fields cl
    Shape NotLiteral Kind Back Found Live Input Early Obj Size) as (d & Later & Entry).
  assert (Model : NativeKernelLinear.builder_at N a ds limits G fuel_bound Linear.empty).
  { unfold N,prim_heap,holds_heap. do 2 (apply builder_above;[|lia]). exact Builder. }
  destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Model) as (fs & This).
  right. right. exists p,(at_cell d),t,1,false,(boolean_reply a p n d),
    (Automatic d::prim_frames n k K),(bool_heap N d),(S d).
  split;[lia|]. split.
  - exact (passage_join _ _ _ _ _ _ Entry (fallback_call E a p N n _ d fs This ltac:(lia))).
  - split;[apply builder_above;[exact Model|lia]|].
    split;[unfold bool_heap,N,prim_heap,holds_heap;do 3 rewrite NativeCxxLogic.fetch_there by lia;exact Input|].
    split;[exact Away|]. split;[exact Size|]. split;[exact (NativeCxxLogic.fetch_here _ _ _ [] _)|].
    split;[change (d <> a);lia|]. split;[unfold fits_width;lia|].
    intros f [v|e] Bad.
    + destruct Bad as (err & -> & Error).
      exact (suspended_refusal E f err k K M _ Error
        (reject_boolean E a p n d M holds addr f err Error)).
    + exists [],f,(Thrown e). split;[lia|]. split;[exact I|]. do 3 apply pass_drop. apply builder_unwind.
Qed.

Lemma literal_prefix : forall E a ds limits G w s z,
  truth_input E a ds limits G (Syntax.Lit w s z).
Proof.
  intros E a ds limits G w s z.
  intros k K M n p holds start Early Back Builder Input Away Size.
  destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Builder) as (fields & Obj).
  pose proof Input as Get. unfold fetch in Get.
  destruct (lookup (root p) M) as [cl|] eqn:Found;[|discriminate Get].
  destruct (current p cl) eqn:Live;[|discriminate Get].
  set (N := lit_heap M n holds p cl).
  assert (This : fetch N (at_cell a) = Some (VObj C_Builder fields)).
  { unfold N,lit_heap,eq_memory,holds_heap. do 2 rewrite NativeCxxLogic.fetch_there by (cbn;lia). exact Obj. }
  destruct (lit_enter E a p k K M n w s z holds cl fields Back Found Live Input (proj2 Size) This)
    as (ret & Reply & Entry).
  destruct (Bool.eqb (negb (Z.eqb z 0)) holds).
  - left. exists (S (S (S n))). split;[lia|].
    unfold accepted in Entry. rewrite (Reply true VUnit) in Entry. refine (passage_join _ [] _ _ [] _ Entry _).
    do 2 apply pass_leave.
    eapply pass_control;[split;[reflexivity|intros;split;[exact I|reflexivity]]|intros;reflexivity|apply resting].
  - right. left. exists ret,(lit_frames n k K),N,(S (S (S (S n)))).
    split;[lia|]. split;[exact Entry|].
    unfold N,lit_heap,eq_memory,holds_heap. do 2 (apply builder_above;[|lia]). exact Builder.
Qed.

Lemma negation_prefix : forall E a ds limits G w s x,
  truth_input E a ds limits G x ->
  truth_input E a ds limits G (Syntax.Prim Syntax.ONot w s [x]).
Proof.
  intros * IH.
  intros k K M n p holds start Early Back Builder Input Away Size.
  destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Builder) as (fields & Obj).
  pose proof Input as Get. unfold fetch in Get.
  destruct (lookup (root p) M) as [cl|] eqn:Found;[|discriminate Get].
  destruct (current p cl) eqn:Live;[|discriminate Get].
  set (b := primitive_pointer p cl). set (term := value_argument b cl 0).
  set (N := primitive_heap M n holds p cl).
  set (F := [Automatic (S (S n));Automatic n]).
  set (J := F ++ Caller k::K).
  set (d := S (S (S (S (S n))))).
  pose proof (primitive_fields a p cl M n holds Syntax.ONot w s [x] fields Back Found Live Input Early Obj) as Data.
  destruct (negation_call E a p cl M n holds w s x k K Data) as (ret & Exit & Text).
  pose proof (prim_enter E a p k K M n _ holds cl 3 (NativeKernelLinear.enc_prim Syntax.ONot w s [x])
      Back Found Live Input eq_refl eq_refl) as Start.
  pose proof (passage_join _ _ _ _ _ _ Start Text) as Test.
  destruct Data as (Slot & _ & Prim & _).
  assert (Args : fetch N (NativeCxxValue.member b F_arguments) = Some (VVec (RClass C_Term) [enc_of_term x])).
  { eapply NativeCxxLogic.fetch_member;[exact Prim|reflexivity]. }
  assert (Read : fetch N term = Some (enc_of_term x)).
  { eapply NativeCxxLogic.fetch_extend;[exact Slot|exact Args|reflexivity]. }
  assert (Model : NativeKernelLinear.builder_at N a ds limits G fuel_bound Linear.empty).
  { unfold N,primitive_heap,prim_heap,holds_heap. do 2 (apply builder_above;[|lia]). exact Builder. }
  pose proof Size as (_ & _ & Fits & _).
  destruct (IH ret J N d term (negb holds) ltac:(lia) ltac:(change (root p < d);lia) Model Read Away Fits)
    as [(g & Later & Done)|[(next & frames & L & g & Later & Call & Kept)|
      (q & ty & t & u & sign & next & frames & L & g & Later & Call & Kept & Fetch & Other & Small &
       TypeOf & Off & Width & Reply)]].
  - left. exists g. split;[lia|].
    refine (passage_join _ [] _ _ [] _ (passage_join _ _ _ _ _ _ Test Done) _).
    cbn [ends]. unfold accepted. rewrite (Exit true VUnit). do 2 apply pass_leave.
    eapply pass_control;[split;[reflexivity|intros;split;[exact I|reflexivity]]|intros;reflexivity|apply resting].
  - right. left. exists next,frames,L,g. split;[lia|].
    exact (conj (passage_join _ _ _ _ _ _ Test Call) Kept).
  - right. right. exists q,ty,t,u,sign,next,frames,L,g. split;[lia|].
    split;[exact (passage_join _ _ _ _ _ _ Test Call)|].
    refine (conj Kept (conj Fetch (conj Other (conj Small (conj TypeOf (conj Off (conj Width _))))))).
    intros f prior Bad. destruct (Reply f prior Bad) as (price & c & result & Time & Error & End).
    exists price,c,result. split;[exact Time|]. split;[exact Error|].
    rewrite <- (app_nil_r price). eapply passage_join;[exact End|].
    destruct result as [v|e].
    + destruct Error as (err & -> & _). cbn [ends]. unfold rejected. rewrite (Exit false err). do 2 apply pass_leave.
      eapply pass_control;[split;[reflexivity|intros;split;[exact I|reflexivity]]|intros;reflexivity|apply resting].
    + do 2 apply pass_drop. apply builder_unwind.
Qed.

Lemma failed_unbounded_prefix : forall E a p cl M n holds k K f result,
  let N := primitive_heap M n holds p cl in
  let b := primitive_pointer p cl in let ret := fit_exact a p n in
  let F := prim_frames n k K in
  early_value result ->
  reject_to E k K M f (ends (from_lhs (at_cell a) b) (Caller ret::F) (State N f) result).
Proof.
  intros * Bad. destruct result as [v|e].
  2: { exists [],f,(Thrown e). split;[lia|]. split;[exact I|].
       refine (passage_join _ [] _ _ [] _ _ _);[exact (value_unwinds E N f (at_cell a) b LeftValue e ret F)|].
       do 2 apply pass_drop. apply builder_unwind. }
  destruct Bad as (err & -> & Error).
  pose proof (value_rejected E N f (at_cell a) b LeftValue err ret F Error) as Exit.
  set (d := after err (S f)) in *.
  assert (Time : f < d) by (unfold d,after;destruct (owns_storage err);lia).
  unfold forwarded in Exit. destruct (refusal E err (S f)) as [e|].
  - exists (copy_request err (S f)),d,(Thrown e). split;[lia|]. split;[exact I|].
    rewrite <- (app_nil_r (copy_request err (S f))). eapply passage_join;[exact Exit|].
    do 2 apply pass_drop. apply builder_unwind.
  - destruct (suspended_refusal E d err k K M _ Error
      (fit_rejected E M n a p cl holds None d err Error)) as (price & c & r & Later & Failure & Out).
    exists (copy_request err (S f) ++ price),c,r. split;[lia|]. split;[exact Failure|].
    exact (passage_join _ _ _ _ _ _ Exit Out).
Qed.

Lemma paired_prefix : forall E a ds limits G o w s x y,
  Linear.is_comparison o = true \/ Linear.is_fits o = true ->
  truth_input E a ds limits G (Syntax.Prim o w s [x;y]).
Proof.
  intros * Op.
  intros k K M n p holds start Early Back Builder Input Away Size.
  destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Builder) as (fields & Obj).
  pose proof Input as Get. unfold fetch in Get.
  destruct (lookup (root p) M) as [cl|] eqn:Found;[|discriminate Get].
  destruct (current p cl) eqn:Live;[|discriminate Get].
  set (b := primitive_pointer p cl). set (N := primitive_heap M n holds p cl).
  set (F := prim_frames n k K). set (d := S (S (S (S (S n))))).
  pose proof Size as (Width & Count & X & Y & _).
  pose proof (primitive_fields a p cl M n holds o w s [x;y] fields Back Found Live Input Early Obj) as Data.
  pose proof (select_truth E a p cl M n holds o w s [x;y] k K Back Found Live Input
    Data Count (andb_false_r _)) as Dispatch.
  unfold selected_command,selected_clock,compares,represents in Dispatch.
  pose proof Data as (Slot & Current & Prim & _ & fs & This).
  assert (Args : fetch N (NativeCxxValue.member b F_arguments) =
      Some (VVec (RClass C_Term) [enc_of_term x;enc_of_term y])).
  { eapply NativeCxxLogic.fetch_member;[exact Prim|reflexivity]. }
  right. right.
  assert (Call : exists ret J c, n < c /\
    passage E [] start (Running (value_call (at_cell a) b cl 0 ret) J (State N c)) /\
    forall f result, early_value result -> reject_to E k K M f (ends ret J (State N f) result)).
  { destruct Op as [Cmp|Fits].
    - rewrite Cmp in Dispatch.
      exists (compare_lhs a p n),F,(S d). split;[lia|].
      split;[exact (passage_join _ _ _ _ _ _ Dispatch (compare_first E a p cl M n holds o w s x y F d Data))|].
      intros f [v|e] Bad.
      + destruct Bad as (err & -> & Error). exact (truth_refusal E f err k K M _ Error
          (reject_comparison E a p n M holds cl (Caller k::K) f err LeftValue Error)).
      + exists [],f,(Thrown e). split;[lia|]. split;[exact I|].
        do 2 apply pass_drop. apply builder_unwind.
    - assert (No : Linear.is_comparison o = false) by (destruct o;discriminate Fits || reflexivity).
      rewrite No,Fits in Dispatch.
      exists (from_lhs (at_cell a) b),(Caller (fit_exact a p n)::F),(S (S d)).
      split;[lia|]. split;[|exact (failed_unbounded_prefix E a p cl M n holds k K)].
      refine (passage_join _ [] _ _ [] _ (passage_join _ _ _ _ _ _ Dispatch
        (exact_called E a p cl M n holds o w s x y F (S d) Data)) _).
      exact (unbounded_first E N (S d) (at_cell a) b o w s x y (fit_exact a p n) F fs cl This Prim Slot Current). }
  destruct Call as (ret & J & c & Later & Text & BackTo).
  exists (value_argument b cl 0),(NativeCxxValue.member b F_type),x,w,s,ret,J,N,c.
  split;[exact Later|]. split;[exact Text|]. split.
  - unfold N,primitive_heap,prim_heap,holds_heap. do 2 (apply builder_above;[|lia]). exact Builder.
  - split;[eapply NativeCxxLogic.fetch_extend;[exact Slot|exact Args|reflexivity]|].
    split;[exact Away|]. split;[exact X|].
    split;[eapply NativeCxxLogic.fetch_member;[exact Prim|reflexivity]|].
    exact (conj Away (conj Width BackTo)).
Qed.

Theorem truth_until_value : forall E a ds limits G t, truth_input E a ds limits G t.
Proof.
  intros E a ds limits G. apply truth_cases.
  - exact (fallback_prefix E a ds limits G).
  - exact (literal_prefix E a ds limits G).
  - exact (negation_prefix E a ds limits G).
  - intros. apply paired_prefix. now left.
  - intros. apply paired_prefix. now right.
Qed.

Lemma truth_declined : forall E a M n q f lhs d rhs j source k K cb env places ret c result,
  let N := truth_store (eq_store M n q 1 false) f lhs d rhs j source in
  let F := truth_stack (Caller k::K) n f d j in
  let leave := fun v => Leave (ret (CReturn v)) in
  truth_return cb -> builder_answer a env places (fun u => Leave (ret u)) k ->
  truth_rejected result ->
  exists price g answer, c <= g /\
    passage E price (ends cb F (State N c) result) (ends leave K (State M g) answer).
Proof.
  intros * Reply (_ & Refuse) Error.
  destruct result as [v|e].
  - destruct Error as (err & -> & Kind).
    exists (copy_request err (S c)),(after err (S c)),(translation_failure E c err).
    split;[unfold after;destruct (owns_storage err);lia|].
    cbn [ends]. unfold rejected. rewrite (Reply false err). do 5 apply pass_leave.
    eapply pass_control;[split;[reflexivity|intros;split;[exact I|reflexivity]]|intros;reflexivity|].
    exact (Refuse E K M c err Kind).
  - exists [],c,(Thrown e). split;[lia|]. do 5 apply pass_drop. apply builder_unwind.
Qed.

Lemma truth_passed : forall E a M n q f lhs d rhs j source k K cb env places ret c fields,
  let N := truth_store (eq_store M n q 1 false) f lhs d rhs j source in
  let F := truth_stack (Caller k::K) n f d j in
  let cmd := request_done a env places (fun u => Leave (ret u)) in
  a < n -> S n < f -> f < d -> d < j ->
  fetch N (at_cell a) = Some (VObj C_Builder fields) ->
  truth_return cb -> builder_answer a env places (fun u => Leave (ret u)) k ->
  passage E [] (ends cb F (State N c) (Normal (accepted VUnit))) (Running cmd K (State M (S c))).
Proof.
  intros * Early Before Later Last Obj Reply (Yes & _).
  assert (This : fetch M (at_cell a) = Some (VObj C_Builder fields)).
  { unfold N,truth_store,eq_store,eq_memory,NativeUnrTableBuildNormalCompare.normalized_pair,
      NativeUnrTableBuildNormalPair.normal_slot in Obj.
    do 5 rewrite NativeCxxLogic.fetch_there in Obj by (cbn;lia). exact Obj. }
  cbn [ends]. unfold accepted. rewrite (Reply true VUnit). do 5 apply pass_leave.
  eapply pass_control;[split;[reflexivity|intros;split;[exact I|reflexivity]]|intros;reflexivity|].
  exact (Yes E K M c VUnit fields This).
Qed.

Theorem truth_before_table : forall i tau own h K k cb env places ret a M n q f lhs d rhs j source
    ds limits G term t holds,
  let N := truth_store (eq_store M n q 1 false) f lhs d rhs j source in
  let F := truth_stack (Caller k::K) n f d j in
  let test := ask_truth a term holds cb in let here := at_host i tau own h test F in
  let entry := (tau,Running test F (State N (S (S j)))) in
  let leave := fun v => Leave (ret (CReturn v)) in
  let next := request_done a env places (fun u => Leave (ret u)) in
  owed i -> fit (environment i) -> client_at i here entry ->
  a < n -> S n < f -> f < d -> d < j ->
  NativeKernelLinear.builder_at N a ds limits G fuel_bound Linear.empty ->
  fetch N (cache_field a) = Some (map_value T_values []) ->
  fetch N term = Some (enc_of_term t) -> root term <> a -> NativeKernelTrees.term_fits t ->
  truth_return cb -> builder_answer a env places (fun u => Leave (ret u)) k ->
  (exists events picks out L key x w s frames resume,
     let cmd := cache_find a key resume in let call := at_host i picks own out cmd frames in
     host_walk here events call /\ client_at i call (picks,Running cmd frames (State L (S key))) /\
     fetch L (cache_field a) = Some (map_value T_values []) /\
     NativeKernelLinearValues.key_fits (w,s,x) /\ fetch L (at_cell key) = Some (enc_typed w s x)) \/
  (exists events picks out clock answer,
     let final := response_point (actual i) picks own out leave K answer 0 in
     host_walk here events final /\ client_at i final (picks,ends leave K (State M clock) answer) /\
     a < clock) \/
  (exists events out clock,
     let call := at_host i tau own out next K in
     host_walk here events call /\ client_at i call (tau,Running next K (State M clock)) /\ j < clock) \/
  (exists events out clock continuation frames L,
     let cmd := impossible_call a continuation in let call := at_host i tau own out cmd frames in
     host_walk here events call /\ client_at i call (tau,Running cmd frames (State L clock)) /\
     NativeKernelLinear.builder_at L a ds limits G fuel_bound Linear.empty /\ j < clock).
Proof.
  intros * Ow Fit At Early Before Later Last Model Empty Input Away Size Reply Answer.
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Input (running_below _ _ _ _ _ _ _ _ At)) as Back.
  assert (Begin : through_call i entry (table_reply i (turn (actual i))) [] entry).
  { apply keep_course;[constructor|intros [Lost|Lost];discriminate]. }
  destruct (truth_until_value (actual i) a ds limits G t cb F N (S (S j)) term holds
    ltac:(lia) Back Model Input Away Size)
    as [(g & Time & Success)|[(cont & J & L & g & Time & Impossible & Current)|
      (p & ty & x & w & s & cont & J & L & g & Time & Get & Current & Read & Off & Small &
       TypeOf & Other & Width & Decline)]].
  - destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Model) as (fields & Obj).
    pose proof (truth_passed (actual i) a M n q f lhs d rhs j source k K cb env places ret g fields
      Early Before Later Last Obj Reply Answer) as Done.
    destruct (client_progress i entry [] (turn (actual i)) tau own h test F N (S (S j)) (fun _ => next)
      K (State M (S g)) (Normal (RVal VUnit)) [] Begin At (passage_join _ _ _ _ _ _ Success Done))
      as (steps & events & out & _ & _ & Move & _ & Seen).
    right. right. left. exists events,out,(S g). split;[exact Move|]. split;[exact Seen|lia].
  - destruct (client_progress i entry [] (turn (actual i)) tau own h test F N (S (S j))
      (fun _ => impossible_call a cont) J (State L g) (Normal (RVal VUnit)) [] Begin At Impossible)
      as (steps & events & out & _ & _ & Move & _ & Seen).
    right. right. right. exists events,out,g,cont,J,L.
    split;[exact Move|]. split;[exact Seen|]. split;[exact Current|lia].
  - destruct (client_progress i entry [] (turn (actual i)) tau own h test F N (S (S j))
      (fun _ => builder_value a p ty cont) J (State L g) (Normal (RVal VUnit)) [] Begin At Get)
      as (steps & events & out & _ & _ & Move & _ & Seen).
    destruct (value_before_table i tau own out cont J L g a p ty ds limits G fuel_bound Linear.empty
      x w s Ow Fit Seen Current Read Off Small TypeOf Other Width)
      as [(hist & picks & held & c & prior & es & Walk & Run & Linked & TimeAt & _ & Failure)|
          (hist & picks & held & c & y & R & es & Walk & _ & Linked & _ & _ & End & Valid & Key & _)].
    + destruct (Decline c prior Failure) as (price & b & r & Large & Error & Old).
      destruct (truth_declined (actual i) a M n q f lhs d rhs j source k K cb env places ret b r Reply Answer Error)
        as (tail & clock & answer & Final & Exit).
      destruct (response_progress i _ es (turn (actual i)) picks own held cont J L c prior leave K
        (State M clock) answer (price ++ tail) Run Linked (passage_join _ _ _ _ _ _ Old Exit))
        as (pre & more & saved & _ & _ & Drop & _ & There).
      right. left. exists (events ++ hist ++ more),picks,saved,clock,answer. split;[|split;[exact There|lia]].
      eapply walks_together;[exact Move|exact (walks_together _ _ _ Walk _ _ Drop)].
    + left. eexists (events ++ hist),picks,held,_,_,y,w,s,_,_.
      split;[exact (walks_together _ _ _ Move _ _ Walk)|]. split;[exact Linked|].
      split;[|exact (conj Valid Key)].
      destruct (builder_tables _ _ _ _ _ _ _ _ _ _ Model End eq_refl eq_refl eq_refl) as (_ & Same & _).
      now rewrite Same.
Qed.

Definition literal_continuation i init es z a :=
  exists front origin start arm st route replies mid post tau own h K c L g,
    let here := at_host i tau own h c K in
    es = front ++ route ++ post /\ runs (initial i init) front origin /\
    snd origin = (A.Point (arm,AtClient st start) start [] replies,0) /\
    NativeUnrTableRouting.clock origin <= a /\ runs origin route mid /\ runs mid post z /\
    host_walk start route here /\ on_client mid here /\
    client_at i here (tau,Running c K (State L g)) /\ a < g /\
    ((exists env places ret rest, c = request_done a env places (fun u => Leave (ret u)) /\
       K = Automatic a::rest) \/
     (exists k ds limits G, c = impossible_call a k /\
       NativeKernelLinear.builder_at L a ds limits G fuel_bound Linear.empty)).

Lemma truth_request : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  forall r b site u rho cmd J held mem,
  let dest := at_host i rho held mem cmd J in
  z = (r,(A.Point (b,AtClient site dest) dest [] u,0)) -> at_table dest = true ->
  declaration_path i init es z (src held mem) a -> In a (map fst (memory (src held mem))) ->
  asking_truth i init es z a ->
  row_origin i init (List.length es) (fst r) cmd (src held mem) \/
    previous_lookup i init es z a \/ literal_continuation i init es z a.
Proof.
  intros * Ready Ow Fit Earlier. intros * End Table Path Live
    (front & origin & start & arm & st & route & replies & mid & post & tau & own & h & K & k & env &
      places & ret & ds & limits & G & M & q & f & lhs & d & rhs & j & source & term & t & holds & cb &
      Split & Begin & Here & Time & Skip & Tail & Moves & On & At & Before & Later & Last &
      Model & _ & Empty & Input & Away & Size & Reply & Answer).
  assert (Call : calling (snd z) = Some dest).
  { rewrite End. change ((if at_table dest then Some dest else None) = Some dest). now rewrite Table. }
  destruct (truth_before_table i tau own h (Automatic a::K) k cb env places ret a M (S a) q f lhs d rhs j source
    ds limits G term t holds Ow Fit At (Nat.lt_succ_diag_r a) Before Later Last Model Empty Input Away Size Reply Answer)
    as [(events & picks & out & L & key & x & w & s & frames & resume & Walk & Seen & Cache & Valid & Key)|
        [(events & picks & out & clock & answer & Walk & Seen & Lesser)|
        [(events & out & g & Walk & Seen & Lesser)|
         (events & out & g & cont & frames & L & Walk & Seen & Current & Lesser)]]].
  - destruct (lookup_in_run i init es z a Ready Ow Fit Earlier front origin (route ++ events)
      start arm st replies picks own out frames resume key w s x L r b site u rho cmd J held mem
      Begin Here Time (walks_together _ _ _ Moves _ _ Walk)
      (ex_intro _ (route ++ post) (conj Split (routed_join _ _ _ _ _ Skip Tail)))
      Seen Cache Valid Key End Table Path) as [Done|Previous];[now left|right;now left].
  - exfalso. refine (builder_left i init es z a Ready Ow Fit Earlier (front ++ route) post mid _ events
      picks own out K ret clock answer M r b site u rho cmd J held mem _ (routed_join _ _ _ _ _ Begin Skip)
      Tail On Walk Seen Lesser End Table Live). now rewrite Split,app_assoc.
  - right. right. destruct (to_next_call _ _ _ Walk _ _ _ _ Tail On Call)
      as (pt & rest & Parts & Head & After & AtNext).
    exists front,origin,start,arm,st,(route ++ events),replies,pt,rest,tau,own,out,(Automatic a::K),
      (request_done a env places (fun u => Leave (ret u))),M,g.
    split;[now rewrite Split,Parts,!app_assoc|]. split;[exact Begin|]. split;[exact Here|].
    split;[exact Time|]. split;[exact (routed_join _ _ _ _ _ Skip Head)|]. split;[exact After|].
    split;[exact (walks_together _ _ _ Moves _ _ Walk)|]. split;[exact AtNext|].
    split;[exact Seen|]. split;[lia|]. left. now exists env,places,ret,K.
  - right. right. destruct (to_next_call _ _ _ Walk _ _ _ _ Tail On Call)
      as (pt & rest & Parts & Head & After & AtNext).
    exists front,origin,start,arm,st,(route ++ events),replies,pt,rest,tau,own,out,frames,
      (impossible_call a cont),L,g.
    split;[now rewrite Split,Parts,!app_assoc|]. split;[exact Begin|]. split;[exact Here|].
    split;[exact Time|]. split;[exact (routed_join _ _ _ _ _ Skip Head)|]. split;[exact After|].
    split;[exact (walks_together _ _ _ Moves _ _ Walk)|]. split;[exact AtNext|].
    split;[exact Seen|]. split;[lia|]. right. now exists cont,ds,limits,G.
Qed.

Definition after_truth i init es z held mem cmd :=
  builder_at_request i init es z held mem cmd /\
  exists a, declaration_path i init es z (src held mem) a /\
    (~ In a (map fst (memory (src held mem))) \/ previous_lookup i init es z a \/
      literal_continuation i init es z a).

Lemma truth_arithmetic_request : forall i init es z R cmd held mem,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  live_arithmetic i init es z R cmd held mem -> pending_lookup i init es z held mem cmd ->
  row_origin i init (List.length es) (fst (fst z)) cmd (src held mem) \/ after_truth i init es z held mem cmd.
Proof.
  intros * Ready Ow Fit Earlier
    (prefix & post & previous & armed & entry & replies & sigma & own & h & k & ret & K & env &
      pc & a & goal & pl & l & U & V & W & X & Y & ds & limits & G & assumptions & facts & proof & P &
      t & ty & A & ar & p & r & b & site & u & rho & J & _ & _ & _ & End & Table & _) (Active & addr & Path & Cases).
  destruct Cases as [Gone|[Prior|Ask]].
  - right. split;[exact Active|]. exists addr. split;[exact Path|now left].
  - right. split;[exact Active|]. exists addr. split;[exact Path|right;now left].
  - destruct (in_dec Nat.eq_dec addr (map fst (memory (src held mem)))) as [Live|Gone].
    2: { right. split;[exact Active|]. exists addr. split;[exact Path|now left]. }
    subst z. destruct (truth_request _ _ _ _ _ Ready Ow Fit Earlier r b site u rho cmd J held mem
      eq_refl Table Path Live Ask) as [Done|Next];[now left|].
    right. split;[exact Active|]. exists addr. split;[exact Path|now right].
Qed.
