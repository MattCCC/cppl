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
From CppL Require Import NativeUnrTableBuildRemainderInsert NativeUnrTableBuildDividend
  NativeUnrTableBuildRunFinish NativeUnrTableBuildRunValue NativeUnrTableBuildRemainder NativeUnrTableBuildQuotient NativeUnrTablePathConvertScope
  NativeUnrTableBuildDivide NativeUnrTableBuildVectorCall NativeUnrTableBuildVector
  NativeUnrTableVariableReturn NativeUnrTableVariableLayout NativeUnrTablePathConverted
  NativeUnrTablePathConvertText NativeUnrTablePathRemainderText NativeUnrTablePathWrapPush
  NativeUnrTablePathSingleton NativeUnrBufferReview.
From CppL Require NativeUnrBufferClosures NativeUnrBufferActive LinearConsistency NativeKernelLinearDivisionModel.
Local Abbreviation route := (@NativeUnrBufferClosures.in_frames unobserved ClientRegion).
Local Abbreviation staged i sigma own h x :=
  ((actual i,(sigma,replay own h x)) : NativeUnrBufferEndpoint.point).
Local Abbreviation host_walk := (walk NativeUnrBufferEndpoint.point event NativeUnrBufferEndpoint.stepP).
Local Abbreviation source i pi := (course drawing reply event count (stepping i) pi).

Local Abbreviation dividend_heap N d f ix iy :=
  (quotient_store (quotient_store N d (V_index ix)) f (V_index iy)).
Local Abbreviation dividend_stack n d f k K :=
  (Automatic f :: Automatic d :: quotient_stack n k K).
From CppL Require NativeKernelLiteral NativeKernelPredicates.
From CppL Require Import NativeUnrTableBuildWrapTools.
Local Opaque NativeUnrMarks.table_here NativeUnrMarks.declared_class NativeUnrMarks.table_entry
  NativeUnrMarks.given_here NativeUnrMarks.iterator_here NativeCxxInteger.convert.

Definition second_operand p cl := extend (generation cl) (NativeCxxValue.member p F_arguments) (PIdx 1).
Definition literal_at p cl := extend (generation cl) (NativeCxxValue.member (second_operand p cl) F_node) (PAlt 1).
Definition literal_decl :=
  SDecl (TyPtr (TyConst TyAuto)) "literal"
    (IEq (ECall (EId "std::get_if" [TyName "Literal" []])
      [EUn UAddr (EMember (EIndex (EMember (EId "primitive" []) "arguments") (EInt 1 SufNone)) "node")])).
Definition literal_test :=
  CExpr (EBin BLogAnd (EBin BNe (EId "literal" []) ENull)
    (EBin BEq (EArrow (EId "literal" []) "type") (EId "type" []))).
Definition divisor_decl :=
  SDecl TyAuto "divisor" (IEq (ECall (EMethod EThis true C_Builder call_value)
    [EIndex (EMember (EId "primitive" []) "arguments") (EInt 1 SufNone); EId "type" []])).
Definition literal_select known rest :=
  SSeq (SIf false SSkip literal_test (SBlock known) SSkip) (SSeq divisor_decl rest).
Definition literal_prefix known rest := SSeq literal_decl (literal_select known rest).

Lemma divisor_site : forall tail,
  remainder_site (dividend_prefix (division_expression_tail tail)) ->
  exists known rest, tail = literal_prefix known rest.
Proof.
  intros * Site.
  assert (At : exists known rest, remainder_site
    (dividend_prefix (division_expression_tail (literal_prefix known rest)))).
  { unfold remainder_site.
    let decl := eval vm_compute in (kernel_function 449) in
    change (exists known rest, decl = Some (division_method
      (guard_stmt (SBlock (SReturnList [])) SSkip (SSeq variable_declaration
        (remainder_prefix (dividend_prefix (division_expression_tail (literal_prefix known rest)))))))).
    do 2 eexists. reflexivity. }
  destruct At as (known & rest & At). unfold remainder_site in Site,At.
  rewrite At in Site. injection Site as <-. now exists known,rest.
Qed.

Definition literal_env a p n d f b l :=
  ("literal",LObj RPtr (at_cell l)) :: remainder_env a p n d f b.
Definition literal_exit n c := Leave (Leave (Leave (Leave (Leave (Leave (Leave (exit_scope n c))))))).
Definition test_literal a p n d f b l tail :=
  run_statement division_kind None (literal_env a p n d f b l) tail
    (fun _ => done CNext) (literal_exit n).
Definition literal_store M (l : nat) which := (l,Cell 0 (VPtr which)) :: M.

Lemma literal_probe : forall E a p n d f b l M K x y cl alt v tail,
  let args := NativeCxxValue.member p F_arguments in
  let addr := extend (generation cl) (NativeCxxValue.member (second_operand p cl) F_node) (PAlt alt) in
  let q := if has_type (RClass C_Literal) v then Some addr else None in
  fetch M args = Some (VVec (RClass C_Term) [enc_of_term x;enc_of_term y]) ->
  lookup (root p) M = Some cl -> current p cl = true ->
  enc_of_term y = VObj C_Term [(F_node,VAlt alt v)] ->
  passage E [] (Running (after_emplace a p n d f b (SSeq literal_decl tail)) K (State M l))
    (Running (test_literal a p n d f b l tail) (Automatic l :: K) (State (literal_store M l q) (S l))).
Proof.
  intros * Args Read Valid Node.
  assert (Field : NativeCxxValue.path args <> []).
  { unfold args,NativeCxxValue.member. cbn [NativeCxxValue.path]. destruct (NativeCxxValue.path p);discriminate. }
  assert (Vector : NativeUnrMarks.table_here NativeUnrRun.kernel_marks division_scope
    (EMember (EId "primitive" []) "arguments") = false) by (vm_compute; reflexivity).
  assert (Right : fetch M (second_operand p cl) = Some (enc_of_term y)).
  { unfold second_operand. eapply NativeCxxLogic.fetch_extend; [exact Read|exact Args|reflexivity]. }
  rewrite Node in Right.
  pose proof (NativeCxxLogic.fetch_member _ _ F_node _ (VAlt alt v) Right eq_refl) as Found.
  expose_source. rewrite Vector.
  eapply pass_inside_load; [exact Args|reflexivity|exact Field|].
  eapply pass_inside_load; [exact Args|reflexivity|exact Field|].
  eapply pass_part; [exact Read|exact Valid|].
  expose_source. eapply pass_inside_load; [exact Found|reflexivity| |].
  { unfold second_operand,NativeCxxValue.member,extend. cbn [NativeCxxValue.path].
    destruct (NativeCxxValue.path p);discriminate. }
  unfold q. destruct (has_type (RClass C_Literal) v) eqn:Test.
  - expose_source. eapply pass_part; [exact Read| |expose_source;apply pass_begin;apply resting].
    change (current (second_operand p cl) cl = true). unfold current,second_operand,extend,NativeCxxValue.member.
    cbn [version is_dynamic]. unfold current in Valid. destruct (version p);[exact Valid|apply Nat.eqb_refl].
  - expose_source. apply pass_begin. apply resting.
Qed.

Definition divisor_tail a p n d f b l tail q :=
  run_statement division_kind None
    (("divisor",LObj (RExp (RClass C_Expression) (RClass C_CoreError)) q) :: literal_env a p n d f b l)
    tail (fun _ => done CNext) (fun u => Leave (literal_exit n u)).
Definition divisor_callback a p n d f b l tail (k : rv -> command) :=
  forall ok v, let result := VExp (RClass C_Expression) (RClass C_CoreError) ok v in
    k (RVal result) = Begin result (divisor_tail a p n d f b l tail).

Lemma read_divisor : forall E a p n d f b l tail c L F x y cl fields,
  let args := NativeCxxValue.member p F_arguments in
  fetch L args = Some (VVec (RClass C_Term) [enc_of_term x;enc_of_term y]) ->
  lookup (root p) L = Some cl -> current p cl = true ->
  fetch L (at_cell a) = Some (VObj C_Builder fields) ->
  exists k, divisor_callback a p n d f b l tail k /\
    passage E [] (Running (test_literal a p n d f b l (SSeq divisor_decl tail)) F (State L c))
      (Running (builder_value a (second_operand p cl) (NativeCxxValue.member p F_type) k)
        F (State L (S c))).
Proof.
  intros * Args AtCell Current Builder.
  assert (Field : NativeCxxValue.path args <> []).
  { unfold args, NativeCxxValue.member. cbn [NativeCxxValue.path]. destruct (NativeCxxValue.path p);discriminate. }
  eexists. split.
  2: {
    expose_source. apply pass_order; intro digit.
    cbv beta.
    lazymatch goal with |- passage _ _ (Running (@in_any_order ?A _ ?us ?fn ?k) _ ?state) _ =>
      let head := eval hnf in us in
      let list := lazymatch head with ?x :: ?t1 =>
        let tail := eval hnf in t1 in lazymatch tail with ?y :: _ => constr:([x;y]) end end in
      change us with list;
      refine (passage_join E [] _ _ [] _
        (arguments_in_order E F state list [RLoc (second_operand p cl);RLoc (NativeCxxValue.member p F_type)] digit _ A fn k) _)
    end.
    - constructor.
      + intro k. remember NativeUnrRun.kernel_marks as marks eqn:Marks.
        assert (Vector : NativeUnrMarks.table_here marks division_scope
          (EMember (EId "primitive" []) "arguments") = false) by (subst; vm_compute; reflexivity).
        expose_source. rewrite Vector.
        eapply pass_inside_load; [exact Args|reflexivity|exact Field|].
        eapply pass_inside_load; [exact Args|reflexivity|exact Field|].
        eapply pass_part; [exact AtCell|exact Current|apply resting].
      + constructor; [intro k; apply resting|constructor].
    - expose_source. eapply pass_peek; [exact Builder|reflexivity|apply resting].
  }
  intros ok ans. reflexivity.
Qed.

Lemma no_literal : forall E a p n d f b l M K known rest,
  let N := literal_store M l None in
  passage E [] (Running (test_literal a p n d f b l (literal_select known rest)) K (State N (S l)))
    (Running (test_literal a p n d f b l (SSeq divisor_decl rest)) K (State N (S l))).
Proof.
  intros.
  expose_source. eapply pass_load; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|].
  expose_source. apply resting.
Qed.

Definition known_start a p n d f b l known rest :=
  NativeUnrTableArguments.remaining division_kind None (SBlock known) SSkip (SSeq divisor_decl rest)
    (fun _ => done CNext) (literal_env a p n d f b l) true (literal_exit n).

Lemma test_literal_type : forall E a p n d f b l M K known rest cl w s u t,
  let q := literal_at p cl in let N := literal_store M l (Some q) in
  fetch N (NativeCxxValue.member q F_type) = Some (type_value u t) ->
  fetch N (NativeCxxValue.member p F_type) = Some (type_value w s) ->
  let cmd := if Normalize.same_int w s u t then known_start a p n d f b l known rest
             else test_literal a p n d f b l (SSeq divisor_decl rest) in
  passage E [] (Running (test_literal a p n d f b l (literal_select known rest)) K (State N (S l)))
    (Running cmd K (State N (S (S l)))).
Proof.
  intros * Literal Ty cmd.
  assert (Mark : NativeUnrMarks.iterator_here NativeUnrRun.kernel_marks division_scope
       (EId "literal" []) = false) by (vm_compute; reflexivity).
  expose_source. eapply pass_load; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|].
  expose_source. eapply two_inputs with (v:=RLoc (NativeCxxValue.member q F_type)) (w:=RLoc (NativeCxxValue.member p F_type)).
  2: { intros k F. apply resting. }
  1: { intros k F. expose_source.
    refine (crossing _ _ (Action Access) _ _ _ _ _ _);
      [split; [reflexivity|intros; exact (conj I eq_refl)]|intros; reflexivity|].
    expose_source. rewrite Mark. expose_source.
    do 2 (eapply pass_load; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source]).
    refine (crossing _ _ (Action Access) _ _ _ _ _ _);
      [split; [reflexivity|intros; exact (conj I eq_refl)]
      |intros; cbn [step NativeUnrMachine.perform];
       rewrite (proj2 (NativeCxxOperands.heap_same_iff _ _) eq_refl); reflexivity
      |apply resting]. }
  expose_source. eapply pass_inside_load; [exact Literal|reflexivity| |].
  { unfold q,literal_at,second_operand,NativeCxxValue.member,extend. cbn [NativeCxxValue.path].
    destruct (NativeCxxValue.path p);discriminate. }
  expose_source. eapply pass_inside_load; [exact Ty|reflexivity| |].
  { unfold NativeCxxValue.member. cbn [NativeCxxValue.path]. destruct (NativeCxxValue.path p);discriminate. }
  destruct (NativeKernelValues.int_compares u (sign_number t) w (sign_number s)) as (ok & Equal & Same).
  expose_source. unfold type_value. rewrite Equal. unfold cmd.
  rewrite (NativeKernelPredicates.same_int_decided _ _ _ _ _ Same). destruct ok;apply resting.
Qed.

Definition encoded_literal w s z := VObj C_Literal [(F_type,type_value w s);(F_value,V_wide z)].
Lemma select_divisor : forall E a p n d f b l M K x y op w s cl known rest,
  let c := after_emplace a p n d f b (literal_prefix known rest) in
  let before := Running c K (State M l) in let F := Automatic l :: K in
  let addr := literal_at p cl in
  NativeCxxLogic.below l M -> lookup (root p) M = Some cl -> current p cl = true ->
  fetch M p = Some (NativeKernelLinear.enc_prim op w s [x;y]) ->
  (exists z, y = Syntax.Lit w s z /\ fetch M addr = Some (encoded_literal w s z) /\
    passage E [] before (Running (known_start a p n d f b l known rest)
      F (State (literal_store M l (Some addr)) (S (S l))))) \/
  (exists ptr clock,
    (forall z, y <> Syntax.Lit w s z) /\ l < clock /\
    passage E [] before (Running (test_literal a p n d f b l (SSeq divisor_decl rest))
      F (State (literal_store M l ptr) clock))).
Proof.
  intros * Below Read Valid Prim.
  destruct (primitive_parts _ _ _ _ _ _ _ Prim) as [Ty Args].
  assert (Older : root p <> l) by exact (Nat.lt_neq _ _ (Below _ _ Read)).
  destruct (NativeKernelLiteral.term_literal_cases y) as [(u & t & v & ->)|[(alt & obj & Node & Other) NotLit]].
  - pose proof (literal_probe E a p n d f b l M K x (Syntax.Lit u t v) cl 1 (encoded_literal u t v)
      (literal_select known rest) Args Read Valid eq_refl) as Step.
    assert (Right : fetch M (second_operand p cl) = Some (enc_of_term (Syntax.Lit u t v))).
    { unfold second_operand. eapply NativeCxxLogic.fetch_extend; [exact Read|exact Args|reflexivity]. }
    pose proof (NativeCxxLogic.fetch_member _ _ F_node _ (VAlt 1 (encoded_literal u t v)) Right eq_refl) as Node.
    assert (Get : fetch M addr = Some (encoded_literal u t v)).
    { unfold addr,literal_at. eapply NativeCxxLogic.fetch_extend; [exact Read|exact Node|reflexivity]. }
    set (N := literal_store M l (Some addr)).
    assert (At : fetch N (NativeCxxValue.member addr F_type) = Some (type_value u t)).
    { unfold N,literal_store. rewrite NativeCxxLogic.fetch_there by exact Older.
      exact (NativeCxxLogic.fetch_member _ _ F_type _ (type_value u t) Get eq_refl). }
    assert (Here : fetch N (NativeCxxValue.member p F_type) = Some (type_value w s)).
    { unfold N,literal_store. now rewrite NativeCxxLogic.fetch_there by exact Older. }
    pose proof (test_literal_type E a p n d f b l M F known rest cl w s u t At Here) as Check.
    destruct (Normalize.same_int w s u t) eqn:Same.
    + unfold Normalize.same_int in Same. apply andb_true_iff in Same as [W Sg].
      apply Nat.eqb_eq in W. pose proof (proj1 (Bool.eqb_true_iff t s) Sg) as Sgn. subst u t.
      left. exists v. split; [reflexivity|]. split; [exact Get|].
      exact (passage_join E [] _ _ [] _ Step Check).
    + right. exists (Some addr),(S (S l)). split.
      { intros z Eq. injection Eq as -> -> ->. unfold Normalize.same_int in Same.
        rewrite Nat.eqb_refl in Same. destruct s; discriminate. }
      split; [lia|exact (passage_join E [] _ _ [] _ Step Check)].
  - pose proof (literal_probe E a p n d f b l M K x y cl alt obj (literal_select known rest)
      Args Read Valid Node) as Step.
    rewrite Other in Step. right. exists None,(S l). split; [exact (NotLit w s)|]. split; [lia|].
    exact (passage_join E [] _ _ [] _ Step (no_literal _ _ _ _ _ _ _ _ _ _ _ _)).
Qed.

Lemma divisor_room : forall ds limits G St w s x y U ix R iy T extra,
  let t := quotient w s x y in let V := Linear.with_div St w s t in
  accounted St ->
  S (List.length (Linear.svalues St)) <= 2 * List.length (Linear.svars St) + extra ->
  NativeKernelLinear.eventually (fun fuel =>
    Linear.variable (signature_of ds) (body_of ds) G (depth limits) fuel V w s [t]) (U,ix) ->
  NativeKernelLinear.eventually (fun fuel =>
    Linear.variable (signature_of ds) (body_of ds) G (depth limits) fuel U w s [remainder_term w s x y]) (R,iy) ->
  value_growth 1 R T -> cache_room extra T.
Proof.
  intros * [OK _] Spare (j & Quot) (l & Rem) Growth.
  specialize (Quot j (le_n j)). specialize (Rem l (le_n l)).
  destruct (quotient_prefix (signature_of ds) (body_of ds) G (depth limits) j St w s x y U ix
    (proj1 (proj2 (translation_accounts _ _ _ _ _))) OK Quot) as (Valid & _ & _ & First).
  pose proof (proj2 (proj1 (proj2 (translation_accounts _ _ _ _ l)) _ _ _ _ _ _ Rem Valid)) as Second.
  unfold cache_room. unfold value_growth in *. lia.
Qed.

Definition literal_clock b := S (S (S (S (S b)))).
Theorem guard_divisor : forall i origin first plan head sigma own h k K a p n d f b L iy v known rest
    ds limits G r T w s tag x y slot gen cq gq xc xg rc rg extra A method j,
  let c := after_emplace a p n d f b (literal_prefix known rest) in
  let l := literal_clock b in let M := rest_terms b L v s iy in
  let J := remainder_stack b (dividend_stack n d f k K) in let F := Automatic l :: J in
  let site := (sigma,Running c J (State M l)) in let node := at_host i sigma own h c J in
  owed i -> fit (environment i) -> copy_walk (actual i) first head node ->
  through_call i origin (table_reply i plan) head site -> client_at i node site ->
  NativeCxxLogic.below b L -> a < b -> fetch L p = Some (NativeKernelLinear.enc_prim tag w s [x;y]) ->
  root p <> a -> NativeKernelLinearValues.key_fits (quotient_key w s x y) ->
  NativeKernelLinear.builder_at L a ds limits G r T -> accounted T ->
  builder_links a L slot gen cq gq xc xg rc rg -> cache_room extra T ->
  (Z.of_nat extra <= 3 * 2 ^ 63)%Z ->
  waiting_closed i own a ds limits G slot gen cq gq A method j xc xg rc rg r ->
  (exists addr z es held,
    let target := known_start a p n d f b l known rest in
    let N := literal_store M l (Some addr) in let endsite := (sigma,Running target F (State N (S (S l)))) in
    let final := at_host i sigma own held target F in
    y = Syntax.Lit w s z /\ fetch N addr = Some (encoded_literal w s z) /\
    copy_walk (actual i) first es final /\
    through_call i origin (table_reply i plan) es endsite /\ client_at i final endsite) \/
  (exists ptr ret clock policy es tau saved Y q result,
    let N := literal_store M l ptr in
    let endsite := (tau,ends ret F (State Y q) result) in
    let final := response_point (actual i) tau own saved ret F result 0 in
    (forall z, y <> Syntax.Lit w s z) /\ l < clock /\ divisor_callback a p n d f b l rest ret /\
    copy_walk (actual i) first es final /\
    through_call i origin (table_reply i policy) es endsite /\ client_at i final endsite /\
    value_state (NativeKernelLinearMembers.value_good ds limits G T y w s)
      N clock a ds limits G r T slot gen cq gq xc xg rc rg Y q result).
Proof.
  intros * Ow Well Prefix Run At Below Older Prim Away Key Model Account Links Room Bound IH.
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Prim Below) as Old.
  assert (Get : fetch M p = Some (NativeKernelLinear.enc_prim tag w s [x;y])).
  { unfold M,rest_terms,sign_heap,operand_store.
    do 3 rewrite NativeCxxLogic.fetch_there by lia. exact Prim. }
  pose proof Get as Version. unfold fetch in Version.
  destruct (lookup (root p) M) as [cl|] eqn:Found; [|discriminate].
  destruct (current p cl) eqn:Current; [|discriminate].
  destruct (select_divisor (actual i) a p n d f b l M J x y tag w s cl known rest
    (running_below _ _ _ _ _ _ _ _ At) Found Current Get)
    as [(z & Eq & Read & Text)|(ptr & tick & Different & Before & Test)].
  - left. set (addr := literal_at p cl). set (cmd := known_start a p n d f b l known rest).
    set (N := literal_store M l (Some addr)).
    destruct (client_progress i origin head plan sigma own h c J M l (fun _ => cmd) F
      (State N (S (S l))) (Normal (RVal VUnit)) [] Run At Text)
      as (es & evs & held & Free & Paid & Walk & Call & Seen).
    exists addr,z,(head ++ es),held. split; [exact Eq|]. split.
    { unfold literal_store. rewrite NativeCxxLogic.fetch_there; [exact Read|].
      change (root p <> l). unfold l,literal_clock. lia. }
    split; [|exact (conj Call Seen)].
    eapply copy_join; [exact Prefix|]. apply followed_copy.
    exists evs. exact (conj (physical_client _ _ _ Walk) (eq_trans Paid (eq_sym Free))).
  - right. set (N := literal_store M l ptr).
    assert (Earlier : root p <> l) by (unfold l,literal_clock;lia).
    assert (Active : NativeKernelLinear.builder_at N a ds limits G r T).
    { unfold N,literal_store,M,rest_terms,sign_heap,operand_store,l,literal_clock.
      do 4 (apply builder_above;[|lia]). exact Model. }
    destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Active) as (fields & Built).
    assert (Same : fetch N p = Some (NativeKernelLinear.enc_prim tag w s [x;y])).
    { unfold N,literal_store. now rewrite NativeCxxLogic.fetch_there by exact Earlier. }
    destruct (primitive_parts _ _ _ _ _ _ _ Same) as [Ty Args].
    assert (Lookup : lookup (root p) N = Some cl).
    { unfold N,literal_store. now rewrite NativeCxxHeapLogic.lookup_cons_ne by exact Earlier. }
    destruct (read_divisor (actual i) a p n d f b l rest tick N F x y cl fields Args Lookup Current Built)
      as (ret & Callback & Text).
    set (arg := second_operand p cl). set (ty := NativeCxxValue.member p F_type).
    set (cmd := builder_value a arg ty ret).
    destruct (client_progress i origin head plan sigma own h c J M l (fun _ => cmd) F
      (State N (S tick)) (Normal (RVal VUnit)) [] Run At (passage_join _ [] _ _ [] _ Test Text))
      as (es & evs & held & Free & Paid & Walk & Call & Seen).
    assert (Path : copy_walk (actual i) first (head ++ es) (at_host i sigma own held cmd F)).
    { eapply copy_join; [exact Prefix|]. apply followed_copy.
      exists evs. exact (conj (physical_client _ _ _ Walk) (eq_trans Paid (eq_sym Free))). }
    assert (Input : fetch N arg = Some (enc_of_term y)).
    { unfold arg,second_operand. eapply NativeCxxLogic.fetch_extend; [exact Lookup|exact Args|reflexivity]. }
    assert (Drop : NativeUnrTableBuildCacheRestore.retained a L N).
    { unfold N,literal_store,M,rest_terms,sign_heap,operand_store,l,literal_clock. apply retain_fields.
      all: do 4 rewrite NativeCxxLogic.fetch_there by (change (root _) with a; lia);reflexivity. }
    destruct Drop as (CX & CR & CV & _ & CD).
    destruct Links as (D & m & vt & B & tr & X & mx & xt & C & mc & ct & Vars & Table & Low & Read & Cache & Range).
    assert (Now : builder_links a N slot gen cq gq xc xg rc rg).
    { exists D,m,vt,B,tr,X,mx,xt,C,mc,ct.
      split; [exact (CV _ _ _ _ _ Vars)|]. split; [exact Table|]. split; [exact Low|].
      split; [exact (eq_trans CD Read)|].
      exact (conj (CX _ _ _ _ _ Cache) (CR _ _ _ _ _ Range)). }
    destruct Key as (Width & _ & _ & _ & Size & _).
    destruct (division_operand i origin first plan (head ++ es) sigma own held ret F N (S tick)
      a arg ty ds limits G r T y w s slot gen cq gq A method j xc xg rc rg extra
      Ow Well Path Call Seen Active Account Input Away Size Ty Away Width Now Room Bound IH)
      as (policy & history & tau & saved & Y & q & result & Later).
    exists ptr,ret,(S tick),policy,history,tau,saved,Y,q,result.
    split; [exact Different|]. split; [lia|exact (conj Callback Later)].
Qed.
