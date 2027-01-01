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

From CppL Require Import NativeUnrTableBuildTruthNegation NativeUnrTableBuildTruthDispatch
  NativeUnrTableStored NativeUnrTableMachine NativeUnrTableBuildWrapTools
  NativeUnrTableBuildSameSign NativeUnrTableBuildEither NativeUnrTableBuildLiteral.
From CppL Require Import NativeUnrTableBuildUnbounded NativeUnrTableBuildProduct NativeUnrTableBuildOutside
  NativeUnrTableBuildTruthLiteral NativeUnrTableStaticProductEntry NativeUnrTableBuildResult
  NativeUnrTableBuildOperands NativeUnrTableBuildContinue.
From CppL Require NativeKernelLinearConstraints.

From CppL Require Import NativeUnrTableBuildRepresentable NativeUnrTablePathEquality NativeUnrTableBuildTruthComparison.

Lemma plain_boolean : forall E a p M n h K d,
  let N := prim_heap M n h None in
  passage E [] (Running (prim_body a p n) K (State N d))
    (Running (fallback_body a p n) K (State N d)).
Proof.
  intros *. expose_source.
  do 3 (eapply pass_load;[exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source]).
  apply resting.
Qed.
Definition bool_heap M (d : nat) := (d,Cell 0 (type_value 1 false))::M.
Definition boolean_reply a p n d :=
  let env := ("boolean_type",LRef (RClass C_IntType) (at_cell d))::prim_env a p n in
  let body := match fallback_tail with SSeq _ tail => tail | _ => SSkip end in
  operand_local env body "boolean" (fun u => Leave (Leave (truth_exit u))).
Lemma fallback_call : forall E a p M n K d fields,
  fetch M (at_cell a) = Some (VObj C_Builder fields) -> a < d ->
  passage E [] (Running (fallback_body a p n) K (State M d))
    (Running (builder_value a p (at_cell d) (boolean_reply a p n d)) (Automatic d::K)
      (State (bool_heap M d) (S d))).
Proof.
  intros * Obj Early. expose_source. apply pass_begin. expose_source.
  eapply pass_peek;[cbn [born memory next];rewrite NativeCxxLogic.fetch_there by (cbn;lia);exact Obj|reflexivity|apply resting].
Qed.

Definition expected_bit (holds : bool) := if holds then 1%Z else 0%Z.
Definition expected_heap M (f : nat) holds := (f,Cell 0 (enc_expression [] (expected_bit holds)))::M.
Definition boolean_return (ret : rv -> command) :=
  forall ok v, let result := RVal (VExp RUnit (RClass C_CoreError) ok v) in
  ret result = Leave (Leave (Leave (Leave (Leave (Return result))))).
From CppL Require Import NativeUnrTableSubtractReference.
From CppL Require NativeUnrTablePathConvertScope.
Lemma expected_assignment : forall E M n a p d f holds rs z fields K,
  let N := held_sub f rs z (bool_heap M d) in
  let L := expected_heap N (S f) holds in
  fetch (impossible_heap N (S f)) (at_cell n) = Some (VBool holds) ->
  fetch L (at_cell a) = Some (VObj C_Builder fields) ->
  exists ret, boolean_return ret /\
    direct_recording E [ChangeCell false (NativeUnrTableSubtractText.constant_field (at_cell (S f)))
      (V_wide (expected_bit holds))]
      (Running (boolean_reply a p n d (successful rs z)) (Automatic d::K)
      (State (bool_heap M d) f))
      (Running (compare_operands false a (expression_pointer f) (at_cell (S f)) ret)
        (Automatic (S f)::Automatic f::Automatic d::K) (State L (S (S (S f))))).
Proof.
  intros * Flag Obj.
  assert (Left : lookup f L = Some (Cell 0
    (VExp (RClass C_Expression) (RClass C_CoreError) true (enc_expression rs z)))).
  { unfold L,expected_heap. rewrite NativeCxxHeapLogic.lookup_cons_ne by lia.
    apply NativeCxxHeapLogic.lookup_cons_eq. }
  eexists;split.
  2: { expose_source. apply (seen_pass_begin ask_event write_event). expose_source.
    eapply (seen_pass_load ask_event write_event);[exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source].
    apply (seen_pass_begin ask_event write_event). expose_source.
    eapply (seen_pass_load ask_event write_event);[exact Flag|reflexivity|reflexivity|expose_source].
    destruct holds;expose_source.
    all: eapply (seen_pass_peek ask_event write_event) with (v:=V_wide 0);
      [unfold fetch;cbn [born memory next root NativeCxxValue.member extend at_cell];
        rewrite NativeCxxHeapLogic.lookup_cons_eq;reflexivity|reflexivity|expose_source].
    all: eapply (seen_pass_write ask_event write_event) with (M:=L) (rs:=[]);
      [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|
       unfold assign;cbn [born memory next root NativeCxxValue.member extend at_cell];
       rewrite NativeCxxHeapLogic.lookup_cons_eq;cbn [update];rewrite Nat.eqb_refl;reflexivity|expose_source].
    all: apply (seen_pass_order ask_event write_event);intro digit;cbv beta;
      refine (seen_passage_join ask_event write_event E [] _ _ [] _
        (NativeUnrTablePathConvertScope.arguments_observed ask_event write_event E _ _
          _ [RLoc (expression_pointer f);RLoc (at_cell (S f))] digit _ _ _ _) _);
      [constructor;
        [intro k;do 2 (expose_source; eapply (seen_pass_load ask_event write_event);
          [exact (NativeCxxHeapLogic.fetch_cell _ _ _ _ Left)|reflexivity|reflexivity|]);
         expose_source; eapply (seen_pass_part ask_event write_event);
          [exact Left|reflexivity|apply (seen_resting ask_event write_event)]
        |constructor;[intro k;apply (seen_resting ask_event write_event)|constructor]]
      |expose_source;eapply (seen_pass_peek ask_event write_event);
        [exact Obj|reflexivity|apply (seen_resting ask_event write_event)]]. }
  intros [] v;reflexivity.
Qed.

Lemma expected_call : forall E M n a p d f holds rs z fields K,
  let N := held_sub f rs z (bool_heap M d) in
  let L := expected_heap N (S f) holds in
  fetch (impossible_heap N (S f)) (at_cell n) = Some (VBool holds) ->
  fetch L (at_cell a) = Some (VObj C_Builder fields) ->
  exists ret, boolean_return ret /\
    passage E [] (Running (boolean_reply a p n d (successful rs z)) (Automatic d::K)
      (State (bool_heap M d) f))
      (Running (compare_operands false a (expression_pointer f) (at_cell (S f)) ret)
        (Automatic (S f)::Automatic f::Automatic d::K) (State L (S (S (S f))))).
Proof.
  intros * Flag Obj.
  destruct (expected_assignment E M n a p d f holds rs z fields K Flag Obj) as (ret & Leave & Text).
  exists ret. split;[exact Leave|].
  exact (recording_cost _ _ _ _ (recorded_client _ _ _ _ Text)).
Qed.

Lemma reject_boolean : forall E a p n d M h addr f err,
  core_error err ->
  passage E (rejection_cost f err)
    (Running (boolean_reply a p n d (RVal (VExp (RClass C_Expression) (RClass C_CoreError) false err)))
      [Automatic d;Automatic (S (S n));Automatic n] (State (bool_heap (prim_heap M n h addr) d) f))
    (ends Return [] (State M (rejection_clock f err)) (rejected_type E f err)).
Proof.
  intros * Err. revert err Err. reject_operand "boolean" 4.
Qed.

Lemma expected_invoked : forall i plan sigma own h k K M n a f lhs x holds tag H ds cs,
  let c := compare_operands false a (expression_pointer f) (at_cell (S f)) k in
  let site := (sigma,Running c K (State M n)) in let first := at_host i sigma own h c K in
  lookup a M = Some (Cell tag (around (with_disjunctions H ds) cs)) ->
  lookup f M = Some (Cell 0 (VExp (RClass C_Expression) (RClass C_CoreError) true (enc_expression lhs x))) ->
  fetch M (at_cell (S f)) = Some (enc_expression [] (expected_bit holds)) ->
  a < f -> received_terms lhs x -> client_at i first site ->
  bounds_exit i site first plan sigma own k K a M H.
Proof.
  intros * Get Left Right Early Lhs At.
  destruct (expression_donor _ _ _ _ n Left Lhs) as (Read & Wide & D & l & Older & Held & Small & _).
  set (Y := loan (header_storage n) Leaf (expected_bit holds) n).
  assert (Terms : holds_terms (memory (blocks Y)) Leaf []) by repeat constructor.
  destruct (equality_invoked i plan sigma own h K M n a (expression_pointer f) (at_cell (S f))
    lhs [] x (expected_bit holds) k D (Auto (expression_pointer f)) l Y (loan_spot (header_storage n)) Leaf
    tag (with_disjunctions H ds) cs Get Read Right ltac:(change (f <> a);lia) ltac:(cbn;lia)
    Wide ltac:(destruct holds;unfold expected_bit,fits_wide;lia) Older Held Small
    (loan_shown _ _ _ _) Terms (NativeCxxLogic.below_nil 0) At)
    as (Q & clock & result & Effect & qs & events & top & Path & Same & After & End & Charge).
  destruct (NativeUnrTablePathEqualityCall.equality_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Get Effect)
    as ([new [xs Written]] & Unit).
  exists qs,top,Q,clock,result. split;[exists events;now split|]. split;[exact After|].
  split;[exact End|]. split;[exact Unit|]. exists new,ds,xs. exact Written.
Qed.

Theorem boolean_complete : forall i sigma own h k K M n a p ds limits G r St t holds
    slot gen cq gq xc xg rc rg,
  let c := ask_truth a p holds k in let site := (sigma,Running c K (State M n)) in
  let first := at_host i sigma own h c K in
  owed i -> fit (environment i) -> client_at i first site ->
  NativeKernelLinear.builder_at M a ds limits G r St ->
  fetch M p = Some (enc_of_term t) -> root p <> a -> NativeKernelTrees.term_fits t ->
  boolean_tail i own site first k K M n a p ds limits G r t holds slot gen cq gq xc xg rc rg ->
  completed_unit i own site first k K M n a ds limits G r
     (truth_post ds limits G St t holds) slot gen cq gq xc xg rc rg.
Proof.
  intros * Ow Fit At Builder Input Away Size
    (Intro & plan & pre & picks & entry & L & addr & d & U & extra &
     Walk & Path & Now & Model & Links & Acc & Room & Bound & Read).
  set (N := prim_heap L n holds addr). set (K0 := prim_frames n k K).
  set (ret := boolean_reply a p n d). set (J := Automatic d :: K0).
  destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Model) as (fields & Obj).
  destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Builder) as (old & Initial).
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Initial (running_below _ _ _ _ _ _ _ _ At)) as Early.
  change (a < n) in Early.
  pose proof (running_below _ _ _ _ _ _ _ _ Now) as Low.
  assert (Later : S (S n) < d) by exact (Low _ _ (NativeCxxHeapLogic.lookup_cons_eq _ _ _)).
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Read Low) as Back.
  assert (Value : complete_value i own site first ret J (bool_heap N d) (S d)
    a ds limits G r U t 1 false slot gen cq gq xc xg rc rg).
  { eapply (linked_operand i site first plan pre picks own entry (fallback_body a p n) K0 N d ret J
      (bool_heap N d) (S d) a p (at_cell d) ds limits G r U t 1 false slot gen cq gq xc xg rc rg extra);
      [exact Ow|exact Fit|exact Walk|exact Path|exact Now| | | |exact Acc|exact Room|exact Bound|
       |exact Away|exact Size| | |].
    - exact (fallback_call (actual i) a p N n K0 d fields Obj ltac:(lia)).
    - apply builder_above;[exact Model|lia].
    - apply links_above;[exact Links|lia].
    - unfold bool_heap. rewrite NativeCxxLogic.fetch_there by lia. exact Read.
    - exact (NativeCxxLogic.fetch_here _ _ _ [] _).
    - cbn;lia.
    - unfold fits_width;lia. }
  destruct Value as (policy & history & tau & held & R & f & prior & Copy & Run & Seen & _ & Post).
  pose proof Post as (Time & (cell & Changed) & _).
  set (B := update a cell L). set (A := prim_heap B n holds addr). set (T := bool_heap A d).
  assert (Shape : R = T).
  { rewrite Changed. unfold T,A,N,bool_heap,prim_heap,holds_heap.
    do 3 rewrite update_cons_ne by lia. reflexivity. }
  rewrite Shape in Run, Seen, Post.
  destruct (operand_cases _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Post) as [Bad|(rs & z & ->)].
  { set (F := [Automatic d;Automatic (S (S n));Automatic n]).
    assert (Stop : exists price state result,
      passage (actual i) price (ends ret F (State T f) prior) (ends Return [] state result) /\
      result <> Normal (accepted VUnit)).
    { destruct prior as [v|e].
      - destruct Bad as [(err & -> & Error)|(e & Bad)];[|discriminate Bad].
        exists (rejection_cost f err),(State B (rejection_clock f err)),(rejected_type (actual i) f err).
        split;[exact (reject_boolean _ a p n d B holds addr f err Error)|apply rejected_guard].
      - exists [],(State B f),(Thrown e). split;[|discriminate].
        do 3 apply pass_drop. apply resting. }
    destruct Stop as (price & state & result & Exit & Err).
    eapply (truth_finish i sigma own h k K M n a p ds limits G r St t holds (S n)
      policy history tau held ret F T f prior price state result);
      [exact Ow|exact At|exact Builder|exact Input|exact Away|exact Size|lia|exact Intro|exact Copy|
       exact Run|exact Seen| |exact Exit|contradiction].
    destruct prior;cbn [F snd ends app scope_on NativeUnrBufferStack.automatics];right;now left. }
  destruct (received_expression _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Post)
    as (Terms & V & Model' & _ & _ & Kept).
  destruct (ready_bounds _ _ _ _ _ _ _ Model') as (tag & H & oldset & cs & GetT).
  set (Y := held_sub f rs z T). set (Z0 := expected_heap Y (S f) holds).
  assert (GetZ : lookup a Z0 = Some (Cell tag (around (with_disjunctions H oldset) cs))).
  { unfold Z0,expected_heap,Y,held_sub. do 2 rewrite NativeCxxHeapLogic.lookup_cons_ne by lia. exact GetT. }
  destruct (bounds_builder _ _ _ _ _ GetZ) as (fields' & Obj').
  assert (Flag : fetch (impossible_heap Y (S f)) (at_cell n) = Some (VBool holds)).
  { unfold impossible_heap,Y,held_sub,T,bool_heap,A,prim_heap.
    do 4 rewrite NativeCxxLogic.fetch_there by (cbn;lia). apply (NativeCxxLogic.fetch_here _ _ _ [] _). }
  destruct (expected_call (actual i) A n a p d f holds rs z fields' K0 Flag Obj')
    as (call & Exit & Text).
  set (cmd := compare_operands false a (expression_pointer f) (at_cell (S f)) call).
  set (F := [Automatic (S f);Automatic f;Automatic d;Automatic (S (S n));Automatic n]).
  set (Stack := Automatic (S f)::Automatic f::J).
  destruct (response_progress i site history policy tau own held ret J T f (Normal (successful rs z))
    (fun _ => cmd) Stack (State Z0 (S (S (S f)))) (Normal (RVal VUnit)) [] Run Seen Text)
    as (es & out & live & Cost & Paid & Step & End & Here).
  destruct (expected_invoked i policy tau own live call Stack Z0 (S (S (S f))) a f rs z holds tag H oldset cs
    GetZ ltac:(unfold Z0,expected_heap;rewrite NativeCxxHeapLogic.lookup_cons_ne by lia;
        apply NativeCxxHeapLogic.lookup_cons_eq)
    (NativeCxxLogic.fetch_here _ _ _ [] _) ltac:(lia) Terms Here)
    as (qs & saved & Q & clock & answer & Trace & InCall & ReturnAt & Unit & new & ns & xs & ->).
  set (cl := Cell new (around (with_disjunctions H ns) xs)).
  set (W := update a cl B).
  assert (Final : update a cl Z0 = expected_heap
      (held_sub f rs z (bool_heap (prim_heap W n holds addr) d)) (S f) holds).
  { unfold Z0,Y,T,A,expected_heap,held_sub,bool_heap,prim_heap,holds_heap.
    do 5 rewrite update_cons_ne by lia. reflexivity. }
  eapply (truth_finish i sigma own h k K M n a p ds limits G r St t holds (S n)
    policy ((history ++ es) ++ qs) tau saved call F (update a cl Z0) clock answer [] (State W clock) answer);
    [exact Ow|exact At|exact Builder|exact Input|exact Away|exact Size|lia|exact Intro| | |exact ReturnAt| | |].
  - eapply copy_join;[|apply followed_copy;exact Trace].
    eapply copy_join;[exact Copy|]. apply followed_copy.
    exists out. exact (conj (physical_client _ _ _ Step) (eq_trans Paid (eq_sym Cost))).
  - apply keep_course;[eapply course_app;[exact (proj1 End)|exact (proj1 InCall)]|].
    destruct answer;intros [Lost|Lost];discriminate Lost.
  - destruct answer;cbn [F snd ends app scope_on NativeUnrBufferStack.automatics];do 3 right;now left.
  - rewrite Final. destruct answer.
    + destruct Unit as (ok & value & ->). cbn [ends]. rewrite Exit. do 5 apply pass_leave. apply resting.
    + do 5 apply pass_drop. apply resting.
  - intros _. unfold T,A,bool_heap,prim_heap,holds_heap in GetT,Kept.
    do 3 rewrite NativeCxxHeapLogic.lookup_cons_ne in GetT by lia.
    do 3 (apply links_below in Kept;[|lia]).
    exact (compared_links _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ GetT Kept).
Qed.

Lemma fallback_entry : forall E a term holds k K M n t j val fields cl,
  enc_of_term t = VObj C_Term [(F_node,VAlt j val)] ->
  has_type (RClass C_Literal) val = false ->
  (has_type (RClass C_Prim) val = false \/
   exists o w s ts, t = Syntax.Prim o w s ts /\
     (Z.eqb (Z.of_nat (op_number o)) 7 && Nat.eqb (List.length ts) 1) = false /\
     compares o ts = false /\ represents o ts = false) ->
  root term < n -> lookup (root term) M = Some cl -> current term cl = true ->
  fetch M term = Some (enc_of_term t) ->
  a < n -> fetch M (at_cell a) = Some (VObj C_Builder fields) -> NativeKernelTrees.term_fits t ->
  let addr := if has_type (RClass C_Prim) val then Some (prim_part term cl j) else None in
  exists f, S (S n) < f /\
    passage E [] (Running (ask_truth a term holds k) K (State M n))
      (Running (fallback_body a term n) (prim_frames n k K) (State (prim_heap M n holds addr) f)).
Proof.
  intros * Shape NotLiteral Kind Back Found Live Input Early Obj Size addr.
  destruct Kind as [Nonprim|(o & w & s & ts & -> & Not & Cmp & Rep)].
  - exists (S (S (S n))). split;[lia|]. unfold addr. rewrite Nonprim.
    pose proof (prim_enter E a term k K M n t holds cl j val Back Found Live Input
      Shape NotLiteral) as Start. cbv zeta in Start. rewrite Nonprim in Start.
    exact (passage_join _ _ _ _ _ _ Start (plain_boolean _ _ _ _ _ _ _ _)).
  - rewrite NativeKernelTrees.enc_term_prim in Shape. injection Shape as <- <-.
    pose proof (primitive_fields a term cl M n holds o w s ts fields Back Found Live Input Early Obj) as Data.
    pose proof (select_truth E a term cl M n holds o w s ts k K Back Found Live Input
      Data (proj1 (proj2 Size)) Not) as Start.
    exists (selected_clock n o ts). split;[unfold selected_clock;destruct (compares o ts);lia|].
    unfold selected_command in Start. rewrite Cmp,Rep in Start.
    exact Start.
Qed.

Lemma other_truth : forall i own a ds limits G r slot gen cq gq xc xg rc rg t j val,
  enc_of_term t = VObj C_Term [(F_node,VAlt j val)] ->
  has_type (RClass C_Literal) val = false ->
  (has_type (RClass C_Prim) val = false \/
   exists o w s ts, t = Syntax.Prim o w s ts /\
     (Z.eqb (Z.of_nat (op_number o)) 7 && Nat.eqb (List.length ts) 1) = false /\
     compares o ts = false /\ represents o ts = false) ->
  truth_at i own a ds limits G r slot gen cq gq xc xg rc rg t.
Proof.
  intros * Shape NotLiteral Kind. unfold truth_at.
  intros * Ow Fit At Builder Links Acc Room Bound Input Away Size.
  eapply (boolean_complete i sigma own h k K M n a term ds limits G r St t holds);
    [exact Ow|exact Fit|exact At|exact Builder|exact Input|exact Away|exact Size|].
  pose proof (running_below _ _ _ _ _ _ _ _ At) as Low.
  destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Builder) as (fields & Obj).
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Obj Low) as Early. change (a < n) in Early.
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Input Low) as Back.
  pose proof Input as Get. unfold fetch in Get.
  destruct (lookup (root term) M) as [cl|] eqn:Found;[|discriminate Get].
  destruct (current term cl) eqn:Live;[|discriminate Get].
  set (cmd := ask_truth a term holds k).
  set (J := prim_frames n k K).
  set (addr := if has_type (RClass C_Prim) val then Some (prim_part term cl j) else None).
  split.
  { exists (prim_body a term n),(Automatic (S (S n))),[Automatic n;Caller Return],
      (prim_heap M n holds addr),(S (S (S n))).
    split;[lia|]. exact (prim_enter (actual i) a term Return [] M n t holds cl j val
      Back Found Live Input Shape NotLiteral). }
  set (N := prim_heap M n holds addr).
  destruct (fallback_entry (actual i) a term holds k K M n t j val fields cl
    Shape NotLiteral Kind Back Found Live Input Early Obj Size) as (f & _ & ToBody).
  destruct (reads_client i (actual_plan i) sigma own cmd K (State M n) _ J (State N f) ToBody h At)
    as (pre & out & live & Walk & Free & Charge & End & Here).
  exists (actual_plan i),pre,sigma,live,M,addr,f,St,extra.
  split;[apply followed_copy;exists out;exact (conj Walk (eq_trans Charge (eq_sym Free)))|].
  split;[exact End|]. split;[exact Here|]. unfold prim_heap,holds_heap.
  split;[do 2 (apply builder_above;[|lia]);exact Builder|].
  split;[do 2 (apply links_above;[|lia]);exact Links|].
  split;[exact Acc|]. split;[exact Room|]. split;[lia|].
  do 2 rewrite NativeCxxLogic.fetch_there by lia. exact Input.
Qed.

Lemma fits_truth : forall i own a ds limits G r slot gen cq gq xc xg rc rg o w s x y,
  Linear.is_fits o = true ->
  truth_at i own a ds limits G r slot gen cq gq xc xg rc rg (Syntax.Prim o w s [x;y]).
Proof.
  intros * Op. unfold truth_at.
  intros * Ow Fit At Builder Links Acc Room Bound Input Away Size.
  destruct (representable_truth i own a ds limits G r slot gen cq gq xc xg rc rg o w s x y Op
    sigma h k K M n St term holds extra Ow Fit At Builder Links Acc Room Bound Input Away Size)
    as [Done|Tail];[exact Done|].
  exact (boolean_complete i sigma own h k K M n a term ds limits G r St _ holds
    slot gen cq gq xc xg rc rg Ow Fit At Builder Input Away Size Tail).
Qed.

Lemma truth_cases : forall C : Syntax.term -> Prop,
  (forall t j val,
    enc_of_term t = VObj C_Term [(F_node,VAlt j val)] ->
    has_type (RClass C_Literal) val = false ->
    (has_type (RClass C_Prim) val = false \/
     exists o w s ts, t = Syntax.Prim o w s ts /\
       (Z.eqb (Z.of_nat (op_number o)) 7 && Nat.eqb (List.length ts) 1) = false /\
       compares o ts = false /\ represents o ts = false) ->
    C t) ->
  (forall w s z, C (Syntax.Lit w s z)) ->
  (forall w s x, C x -> C (Syntax.Prim Syntax.ONot w s [x])) ->
  (forall o w s x y, Linear.is_comparison o = true -> C (Syntax.Prim o w s [x;y])) ->
  (forall o w s x y, Linear.is_fits o = true -> C (Syntax.Prim o w s [x;y])) ->
  forall t, C t.
Proof.
  intros C Other Literal Negate Comparison Fits t. remember (NativeKernelSizes.term_size t) as j.
  assert (Size : NativeKernelSizes.term_size t <= j) by lia. clear Heqj. revert t Size.
  induction j as [|j IH];intros t Size.
  { destruct t;cbn [NativeKernelSizes.term_size] in Size;lia. }
  destruct t as [v|w s v|d ts|o w s ts|D l t|D t u|F b|o T ts].
  all: try solve [eapply Other;[reflexivity|reflexivity|left;reflexivity]].
  - apply Literal.
  - destruct ts as [|x [|y [|z ts]]].
    2: { destruct (Z.eqb (Z.of_nat (op_number o)) 7) eqn:Op.
      - assert (o = Syntax.ONot) by (destruct o;discriminate Op || reflexivity).
        subst o. apply Negate. apply IH. cbn [NativeKernelSizes.term_size fold_right] in Size;lia.
      - eapply Other;[reflexivity|reflexivity|right].
        exists o,w,s,[x]. rewrite Op. split;[reflexivity|].
        split;[reflexivity|]. split;apply andb_false_r. }
    2: { destruct (Linear.is_comparison o) eqn:Cmp;[now apply Comparison|].
      destruct (Linear.is_fits o) eqn:Rep;[now apply Fits|].
      eapply Other;[reflexivity|reflexivity|right].
      exists o,w,s,[x;y]. unfold compares,represents. rewrite Cmp,Rep.
      split;[reflexivity|]. split;[apply andb_false_r|]. now split. }
    all: eapply Other;[reflexivity|reflexivity|right];do 4 eexists;
      split;[reflexivity|];split;[apply andb_false_r|split;apply andb_false_r].
Qed.

Theorem truth_invoked : forall i own a ds limits G r slot gen cq gq xc xg rc rg t,
  truth_at i own a ds limits G r slot gen cq gq xc xg rc rg t.
Proof.
  intros i own a ds limits G r slot gen cq gq xc xg rc rg.
  apply truth_cases.
  - exact (other_truth i own a ds limits G r slot gen cq gq xc xg rc rg).
  - exact (literal_truth i own a ds limits G r slot gen cq gq xc xg rc rg).
  - exact (negated_truth i own a ds limits G r slot gen cq gq xc xg rc rg).
  - exact (comparison_truth i own a ds limits G r slot gen cq gq xc xg rc rg).
  - exact (fits_truth i own a ds limits G r slot gen cq gq xc xg rc rg).
Qed.
