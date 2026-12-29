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

Definition primitive_pointer p cl := prim_part p cl 3.
Definition primitive_heap M n h p cl := prim_heap M n h (Some (primitive_pointer p cl)).
Definition primitive_data a p cl M n h o w s ts :=
  let b := primitive_pointer p cl in let N := primitive_heap M n h p cl in
  lookup (root b) N = Some cl /\ current b cl = true /\
  fetch N b = Some (NativeKernelLinear.enc_prim o w s ts) /\
  fetch N (at_cell n) = Some (VBool h) /\
  exists fields, fetch N (at_cell a) = Some (VObj C_Builder fields).

Lemma primitive_fields : forall a p cl M n h o w s ts fields,
  root p < n -> lookup (root p) M = Some cl -> current p cl = true ->
  fetch M p = Some (enc_of_term (Syntax.Prim o w s ts)) ->
  a < n -> fetch M (at_cell a) = Some (VObj C_Builder fields) ->
  primitive_data a p cl M n h o w s ts.
Proof.
  intros * Early At Live Arg Back Obj.
  set (b := primitive_pointer p cl).
  rewrite NativeKernelTrees.enc_term_prim in Arg.
  assert (Node : fetch M (NativeCxxValue.member p F_node) = Some (VAlt 3 (NativeKernelLinear.enc_prim o w s ts))).
  { eapply NativeCxxLogic.fetch_member;[exact Arg|reflexivity]. }
  assert (Prim : fetch M b = Some (NativeKernelLinear.enc_prim o w s ts)).
  { eapply NativeCxxLogic.fetch_extend;[exact At|exact Node|reflexivity]. }
  unfold primitive_data,primitive_heap,prim_heap,holds_heap.
  split;[do 2 rewrite NativeCxxHeapLogic.lookup_cons_ne by (cbn;lia); exact At|].
  split.
  - unfold fetch in Prim. change (root b) with (root p) in Prim. rewrite At in Prim.
    destruct (current b cl) eqn:Used;[exact Used|discriminate Prim].
  - split;[rewrite !NativeCxxLogic.fetch_there by (cbn;lia);exact Prim|].
    split.
    + rewrite NativeCxxLogic.fetch_there by (cbn;lia). exact (NativeCxxLogic.fetch_here _ _ _ [] _).
    + exists fields. rewrite !NativeCxxLogic.fetch_there by (cbn;lia). exact Obj.
Qed.

Local Opaque NativeCxxSemantics.enumerator.
Lemma negation_number : NativeCxxSemantics.enumerator kernel_names division_scope "PrimOp::Not" =
  Some (VEnum E_PrimOp 7).
Proof. vm_compute. reflexivity. Qed.

Lemma primitive_marks : forall b,
  NativeUnrMarks.iterator_here NativeUnrRun.kernel_marks division_scope
    (EId "primitive" []) = false /\
  NativeUnrMarks.table_here NativeUnrRun.kernel_marks division_scope
    (EArrow (EId "primitive" []) "arguments") = false /\
  NativeCxxValue.path (NativeCxxValue.member b F_arguments) <> [].
Proof.
  intro b. split;[vm_compute;reflexivity|]. split;[vm_compute;reflexivity|].
  unfold NativeCxxValue.member. cbn [NativeCxxValue.path]. destruct (NativeCxxValue.path b);discriminate.
Qed.

Definition rest_truth a p n body :=
  run_statement division_kind None (prim_env a p n) body (fun _ => done CNext)
    (fun u => Leave (truth_exit u)).
Definition branch_truth a p n code (test : bool) :=
  match code with
  | SSeq (SIf _ _ _ yes _) rest =>
    if test then
       run_statement division_kind None (prim_env a p n) yes (fun _ => done CNext)
         (fun z => then_ (done z)
            (run_statement division_kind None (prim_env a p n) rest (fun _ => done CNext))
            (fun u => Leave (truth_exit u)))
    else rest_truth a p n rest
  | _ => fault Control Return
  end.
Lemma test_negation : forall E a p cl M n h o w s ts k K,
  let b := primitive_pointer p cl in let N := primitive_heap M n h p cl in
  let J := prim_frames n k K in
  primitive_data a p cl M n h o w s ts ->
  fits_size (List.length ts) ->
  passage E [] (Running (prim_body a p n) J (State N (S (S (S n)))))
    (Running (branch_truth a p n prim_tail
      (Z.eqb (Z.of_nat (op_number o)) 7 && Nat.eqb (List.length ts) 1)) J (State N (S (S (S (S n)))))).
Proof.
  intros E a p cl M n h o w s ts k K b N J H Size.
  unfold primitive_data in H. destruct H as (At & Live & Prim & Flag & fields & Builder).
  assert (Op : fetch N (NativeCxxValue.member b F_op) = Some (VEnum E_PrimOp (Z.of_nat (op_number o)))).
  { eapply NativeCxxLogic.fetch_member;[exact Prim|reflexivity]. }
  assert (Args : fetch N (NativeCxxValue.member b F_arguments) = Some (VVec (RClass C_Term) (map enc_of_term ts))).
  { eapply NativeCxxLogic.fetch_member;[exact Prim|reflexivity]. }
  expose_source.
  eapply pass_load;[exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source].
  apply pass_order. intro op_digit. cbv beta.
  bounds_arguments E op_digit [RLoc (NativeCxxValue.member b F_op); RVal (VEnum E_PrimOp 7)].
  - apply Forall2_cons;[intro|apply Forall2_cons;[intro;expose_source;rewrite negation_number;apply resting|constructor]].
    expose_source. apply pass_remember. expose_source.
    do 2 (eapply pass_load;[exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source]).
    apply pass_unchanged;[reflexivity|apply resting].
  - expose_source.
    eapply pass_load;[exact Op|reflexivity|reflexivity|expose_source].
    destruct (Z.eqb (Z.of_nat (op_number o)) 7);expose_source;[|apply resting].
    destruct (primitive_marks b) as (Plain & Vector & Field).
    rewrite Plain. expose_source.
    do 2 (eapply pass_load;[exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source]).
    rewrite Vector. expose_source.
    eapply pass_inside_load;[exact Args|reflexivity|exact Field|expose_source].
    change (if (32 <=? 64)%Z then KU 64 else KI 32) with (KU 64).
    rewrite map_length,(size_converted _ Size),(NativeCxxInteger.convert_in_kind (KU 64) 1 eq_refl).
    replace (Z.eqb (Z.of_nat (List.length ts)) 1) with (Nat.eqb (List.length ts) 1).
    2: { destruct (List.length ts) as [|[|m]];try reflexivity.
         symmetry. apply Z.eqb_neq. lia. }
    destruct (Nat.eqb (List.length ts) 1);apply resting.
Qed.

Lemma negation_call : forall E a p cl M n h w s x k K,
  let b := primitive_pointer p cl in let N := primitive_heap M n h p cl in
  let J := prim_frames n k K in
  primitive_data a p cl M n h Syntax.ONot w s [x] ->
  exists ret, truth_reply ret /\
  passage E [] (Running (prim_body a p n) J (State N (S (S (S n)))))
    (Running (ask_truth a (value_argument b cl 0) (negb h) ret) J (State N (S (S (S (S (S n))))))).
Proof.
  intros * Data.
  pose proof (test_negation E a p cl M n h Syntax.ONot w s [x] k K Data
      ltac:(unfold fits_size;cbn;lia)) as Test.
  destruct Data as (At & Live & Prim & Flag & fields & Builder).
  assert (Args : fetch N (NativeCxxValue.member b F_arguments) = Some (VVec (RClass C_Term) [enc_of_term x])).
  { eapply NativeCxxLogic.fetch_member;[exact Prim|reflexivity]. }
  eexists. split.
  2: { eapply (passage_join E [] _ _ [] _ Test). expose_source.
    destruct (primitive_marks b) as (Plain & Vector & Field).
    apply pass_order. intro digit. cbv beta.
    bounds_arguments E digit [RLoc (value_argument b cl 0);RVal (VBool (negb h))].
    + apply Forall2_cons;[intro|apply Forall2_cons;[intro|constructor]].
      * expose_source. rewrite Plain. expose_source.
        do 2 (eapply pass_load;[exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source]).
        rewrite Vector. expose_source.
        do 2 (eapply pass_inside_load;[exact Args|reflexivity|exact Field|expose_source]).
        eapply pass_part;[exact At|exact Live|apply resting].
      * expose_source. eapply pass_load;[exact Flag|reflexivity|reflexivity|destruct h;apply resting].
    + expose_source. eapply pass_peek;[exact Builder|reflexivity|apply resting]. }
  intros [] v;reflexivity.
Qed.

Theorem negated_truth : forall i own a ds limits G r slot gen cq gq xc xg rc rg w s x,
  truth_at i own a ds limits G r slot gen cq gq xc xg rc rg x ->
  truth_at i own a ds limits G r slot gen cq gq xc xg rc rg (Syntax.Prim Syntax.ONot w s [x]).
Proof.
  intros * IH sigma h k K M n St p holds extra cmd site first
    Ow Fit At Builder Links Acc Room Bound Input Away Size.
  pose proof (running_below _ _ _ _ _ _ _ _ At) as Low.
  destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Builder) as (fields & Obj).
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Obj Low) as Early. change (a < n) in Early.
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Input Low) as Back.
  pose proof Input as Get. unfold fetch in Get.
  destruct (lookup (root p) M) as [cl|] eqn:Found;[|discriminate Get].
  destruct (current p cl) eqn:Live;[|discriminate Get].
  set (b := primitive_pointer p cl). set (term := value_argument b cl 0).
  set (N := primitive_heap M n holds p cl).
  set (F := [Automatic (S (S n));Automatic n]).
  set (J := F ++ Caller k::K).
  set (d := S (S (S (S (S n))))).
  pose proof (primitive_fields a p cl M n holds Syntax.ONot w s [x] fields Back Found Live Input Early Obj) as Data.
  destruct (negation_call (actual i) a p cl M n holds w s x k K Data) as (ret & Exit & Text).
  pose proof (prim_enter (actual i) a p k K M n _ holds cl 3 (NativeKernelLinear.enc_prim Syntax.ONot w s [x])
      Back Found Live Input eq_refl eq_refl) as Start.
  set (test := ask_truth a term (negb holds) ret).
  destruct (reads_client i (actual_plan i) sigma own cmd K (State M n) test J (State N d)
    (passage_join _ _ _ _ _ _ Start Text) h At)
    as (pre & out & live & Walk & Free & Charge & End & Here).
  destruct Data as (Slot & _ & Prim & _).
  assert (Args : fetch N (NativeCxxValue.member b F_arguments) = Some (VVec (RClass C_Term) [enc_of_term x])).
  { eapply NativeCxxLogic.fetch_member;[exact Prim|reflexivity]. }
  assert (Read : fetch N term = Some (enc_of_term x)).
  { eapply NativeCxxLogic.fetch_extend;[exact Slot|exact Args|reflexivity]. }
  assert (Model : NativeKernelLinear.builder_at N a ds limits G r St).
  { unfold N,primitive_heap,prim_heap,holds_heap. do 2 (apply builder_above;[|lia]). exact Builder. }
  assert (Current : builder_links a N slot gen cq gq xc xg rc rg).
  { unfold N,primitive_heap,prim_heap,holds_heap. do 2 (apply links_above;[|lia]). exact Links. }
  pose proof Size as (_ & _ & Fits & _).
  destruct (IH sigma live ret J N d St term (negb holds) extra Ow Fit Here Model Current Acc Room Bound Read Away Fits)
    as (plan & qs & picks & top & R & clock & answer & Copy & Path & Seen & _ & (cell & Put) & _ & Unit & Keep).
  set (B := update a cell M).
  assert (Shape : R = primitive_heap B n holds p cl).
  { rewrite Put. unfold N,primitive_heap,prim_heap,holds_heap. do 2 rewrite update_cons_ne by lia. reflexivity. }
  set (policy := combine_turns (sigma,Running test J (State N d)) (actual_plan i) plan).
  eapply (truth_finish i sigma own h k K M n a p ds limits G r St (Syntax.Prim Syntax.ONot w s [x]) holds (S n)
    policy (pre ++ qs) picks top ret F R clock answer [] (State B clock) answer);
    [exact Ow|exact At|exact Builder|exact Input|exact Away|exact Size|lia| | | |exact Seen| | |].
  - exists (prim_body a p n),(Automatic (S (S n))),[Automatic n;Caller Return],N,(S (S (S n))).
    split;[lia|]. exact (prim_enter (actual i) a p Return [] M n _ holds cl 3
      (NativeKernelLinear.enc_prim Syntax.ONot w s [x]) Back Found Live Input eq_refl eq_refl).
  - eapply copy_join;[|exact Copy]. apply followed_copy. exists out. exact (conj Walk (eq_trans Charge (eq_sym Free))).
  - eapply join_same;[exact End|exact Path|destruct answer;intros [Lost|Lost];discriminate Lost].
  - destruct answer;now left.
  - rewrite Shape. destruct answer as [v|e].
    + assert (ReturnValue : unit_answer (Normal v)).
      { destruct Unit as [(_ & -> & _)|(err & -> & _)];[now exists true,VUnit|now exists false,err]. }
      destruct ReturnValue as (ok & value & ->). cbn [ends]. rewrite Exit. do 2 apply pass_leave. apply resting.
    + do 2 apply pass_drop. apply resting.
  - intro Accept. specialize (Keep Accept). rewrite Shape in Keep.
    unfold primitive_heap,prim_heap,holds_heap in Keep.
    do 2 (apply links_below in Keep;[|lia]). exact Keep.
Qed.
