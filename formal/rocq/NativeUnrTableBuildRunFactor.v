From Stdlib Require Import List String Bool ZArith Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxSemantics
  NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelInterface NativeKernelLinearState NativeKernelOrderedTable
  NativeUnrTarget NativeUnrMachine NativeUnrLibrary NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform
  NativeUnrKernelMembers NativeUnrPlatforms NativeUnrBufferMachine NativeUnrTableStored
  NativeUnrTableMachine NativeUnrTableTree NativeUnrTableLogic NativeUnrTableSearch NativeUnrTableAgreement
  NativeUnrTableCompared NativeUnrTablePickedPolicy NativeUnrTablePickedWalk NativeUnrTableCallbacks
  NativeUnrTablePickedDivisions NativeUnrTablePickedHost NativeUnrTableProjection NativeUnrTablePicks
  NativeUnrSpecialSource NativeUnrSpecialCode NativeUnrTableQuestions NativeUnrTableMembers
  NativeUnrTableSites NativeUnrTableCode NativeUnrTableTurns.
From CppL Require Syntax NativeCxxLogic NativeCxxHeapLogic NativeKernelLinear NativeKernelTrees NativeKernelValues NativeKernelLinearMembers
  NativeUnrBufferEndpoint NativeUnrBufferHost NativeUnrBufferEvidence NativeKernelLinearRanges
  NativeUnrBufferJoin NativeUnrBufferSteps NativeUnrBufferSource NativeUnrBufferClient
  NativeCxxOperands NativeUnrMarks NativeUnrRun NativeUnrRunWithin NativeUnrSource
  NativeUnrTableInsert NativeUnrTableStack NativeUnrTableStable NativeKernelLinearValues NativeUnrOpaque
  NativeUnrTableRank NativeUnrTableValues NativeCxxInteger NativeCxxMaps NativeUnrTableBound NativeCxxOrderBridge NativeUnrCalls NativeUnrBufferTags.
From CppL Require Import NativeUnrTableDispatch NativeUnrTableSource
  NativeUnrTableBirth NativeUnrTableArguments NativeUnrTablePathStep NativeUnrTableRegistrationHost NativeUnrTableSubtractCalls
  NativeUnrTableSubtractBridge NativeUnrTableSubtractReference NativeUnrTableSubtractDispatch NativeUnrTableClientPath NativeUnrTableRegistrationConstrain.
From CppL Require Import NativeUnrTableSubtractResult NativeUnrTableSubtractText NativeUnrTableRangeSteps NativeUnrTableBuildEmpty.
From CppL Require NativeUnrTablePathRepeat NativeKernelSubtractDiagnostic.
From CppL Require NativeCxxFrames Linear Normalize NativeKernelLinearTranslation NativeKernelCheckRefinement NativeKernelLinearConstraints NativeUnrTablePathRecurse NativeUnrBufferFuel.
From CppL Require Import NativeUnrTableRegistrationInput.
From CppL Require Import NativeUnrTableBuildPrefix NativeUnrTableBuildPrefixKey NativeUnrTableBuildPrefixExit.
From CppL Require Import NativeUnrTableBuildPrefixFlow NativeUnrTableCache.
From CppL Require NativeUnrTablePathConvertScope NativeUnrTablePathValue NativeKernelPolynomial NativeKernelLinearValue NativeKernelLinearSteps.
From CppL Require Import NativeUnrTableBuildPoly NativeUnrTableBuildWrapTail NativeUnrTableBuildWrapRange.
From CppL Require Import NativeUnrTableSubtractCopy NativeUnrTableBuildBounded.
From CppL Require LinearConsistency NativeUnrTableValueLookup
  NativeUnrTablePathCoverage NativeUnrTableCombination NativeUnrTableSubtractRelease.
From CppL Require Import NativeUnrTableBuildRead NativeUnrTableBuildTogether
  NativeUnrTableValuesReceipt NativeUnrTableValuesClient NativeUnrTableSave
  NativeUnrTableBuildCacheModel NativeUnrTablePathFind.
From CppL Require Import NativeUnrTableBuildCached NativeUnrTableBuildWrapBound
  NativeUnrTableBuildWrapEnd NativeUnrTableBuildPush NativeUnrTableBuildWrapInsert.
From CppL Require NativeUnrTableBuildMonomials NativeUnrTablePathMove Semantics.
From CppL Require Import NativeUnrTableBuildCacheTail.
From CppL Require Import NativeUnrTableBuildReturn NativeUnrTableBuildCacheFinite.
From CppL Require Import NativeUnrTableBuildCacheRead.
From CppL Require Import NativeUnrTableBuildCacheScalar NativeUnrTableBuildCacheExact.
From CppL Require Import NativeUnrTableBuildCacheFinish.
From CppL Require Import NativeUnrTableValueLookup NativeUnrTableRegistrationNext
  NativeUnrTableRegistrationFlow NativeUnrTableDepth NativeUnrTablePathRanges NativeUnrTableBuilder.
From CppL Require NativeKernelProjectionApart.
From CppL Require Import NativeUnrTableBuildCacheRestore NativeUnrTableBuildCacheMiss
  NativeUnrTableStaticProductLookup.
Import BodySteps NativeUnrRun.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Abbreviation charged := NativeUnrTableStack.charged.

Local Abbreviation index St := (List.length (Linear.svars St)).

Local Abbreviation fuel_place a := (NativeKernelLinearRanges.fuel_place a).
Local Abbreviation local_heap a M n f w s v :=
  (prepared_memory (memory (frame_at a M n true)) f w s v).
Local Abbreviation local_stack n f v k K :=
  (prepared_stack f (key_cell v f) (division_stack n k K)).

From CppL Require Import NativeUnrTableBuildCacheOpen NativeUnrTablePathState NativeUnrTableBuildMonomials
  NativeUnrTableBuildFactorResult NativeUnrTableBuildFactorResponse
  NativeUnrTableVariableInvocation NativeUnrTableVariableResult NativeUnrTablePathBorrow
  NativeUnrTablePathCoverage NativeUnrTablePathReturn NativeUnrTablePathGuard.
From CppL Require NativeKernelLinearValueModel NativeUnrTablePathValue.
Module P := NativeUnrTablePathValue.
Local Abbreviation progress_at ds L G prior w s ms :=
  (NativeKernelLinearValueModel.gathered (signature_of ds) (body_of ds) G (S (max_term_depth L))
    prior w s ms).

Lemma local_tables : forall a M d w s poly g rs,
  a < d -> retained a M (expression_cells M d w s poly g rs 0) /\
    retained a (expression_cells M d w s poly g rs 0) M.
Proof.
  intros a M d w s poly g rs Low. split;apply retain_fields.
  all: unfold expression_cells;rewrite !NativeCxxLogic.fetch_there by (change (root _) with a;lia);reflexivity.
Qed.

(* These are the actual arguments and the suspended continuation at a
   recursive selector. The prefix starts at the original call of value. *)
Definition recursive_factor i origin first own K n a term ty f key d ret w s poly
    ds limits G budget prior slot gen cq gq A method part xc xg rc rg initial
    (position : nat -> list (nat * Z) -> option (list place) -> Linear.state -> Prop) :=
  exists plan prefix sigma h M c j g rs route St fs cf ts B tree dt,
    let N := expression_cells M d w s poly g rs 0 in
    let p := P.item_at d 0 j in let q := factor_slot p in
    let k := factor_callback (prepared_env a term ty n f key) ret d w j route in
    let cmd := borrow_call a ty q k in let site := (sigma,Running cmd K (State N c)) in
    let point := at_host i sigma own h cmd K in
    let close := variable_completed i site [] (turn (actual i)) site own h k K a N c ds limits G
      budget St prior w s (fst poly) j fs cf ts rs in
    NativeKernelLinearMembers.moved a initial M /\ position j rs route St /\
    followed first prefix point /\ through_call i origin (table_reply i plan) prefix site /\
    client_at i point site /\ S d < c /\ NativeCxxLogic.below d M /\
    NativeKernelLinear.builder_at M a ds limits G budget St /\
    accounted prior /\ progress_at ds limits G prior w s (fst poly) j St ts rs /\
    nth_error (fst poly) j = Some (fs,cf) /\ fs <> [] /\
    fetch M ty = Some (type_value w s) /\ root ty <> a /\
    (exists R tc donor, natural_table T_terms R tc 0 donor (map fst rs) /\
      holds_terms (memory (blocks R)) donor rs) /\
    fetch N p = Some (NativeKernelLinear.enc_monomial (fs,cf)) /\ root p <> a /\
    variable_nested i site point own a N c k K ty q ds limits G budget St w s fs
      slot gen cq gq tree dt A B method part xc xg rc rg close.

Theorem run_factor : forall i origin first own K n a term ty f key d ret w s poly
    ds limits G budget prior slot gen cq gq A method part xc xg rc rg
    base prefix sigma h M c cmd j g rs route St fs cf ts v
    D m vt B tree X mx xt C mc ct R tc donor,
  let N := expression_cells M d w s poly g rs 0 in
  let env := prepared_env a term ty n f key in
  let p := P.item_at d 0 j in let k := factor_callback env ret d w j route in
  let b := P.entry_clock route c in let call := borrow_call a ty (factor_slot p) k in
  let site := (sigma,Running cmd K (State N c)) in let point := at_host i sigma own h cmd K in
  owed i -> fit (environment i) -> NativeCxxLogic.below d M ->
  NativeKernelLinear.builder_at M a ds limits G budget St -> accounted prior ->
  progress_at ds limits G prior w s (fst poly) j St ts rs ->
  poly = Normalize.read w s v -> NativeKernelLinear.polynomial_fits w s poly ->
  nth_error (fst poly) j = Some (fs,cf) ->
  fetch M ty = Some (type_value w s) -> root ty <> a -> Syntax.int_ty_ok w s = true ->
  variable_link a M D m slot gen vt -> table_in (memory B) cq gq tree ->
  NativeCxxLogic.below (next B) (memory B) ->
  fetch M (divisions_field a) = Some (map_value T_divisions (rows tree)) ->
  cache_link a M X mx xc xg xt -> range_link a M C mc rc rg ct ->
  natural_table T_terms R tc 0 donor (map fst rs) -> holds_terms (memory (blocks R)) donor rs ->
  followed first prefix point -> through_call i origin (table_reply i base) prefix site ->
  client_at i point site ->
  passage (actual i) [] (Running cmd K (State N c)) (Running call K (State N b)) ->
  recursive_factor i origin first own K n a term ty f key d ret w s poly ds limits G budget prior
    slot gen cq gq A method part xc xg rc rg M (fun k ys turn U => k = j /\ ys = rs /\ turn = route /\ U = St) \/
  (exists Q, NativeKernelLinearMembers.moved a M Q /\ NativeCxxLogic.below d Q /\
    NativeKernelLinear.level_at Q a budget /\
    exists policy tau tag ys status,
      let advance := match status with
        | Normal CNext => after_operand env ret d w route
        | _ => factor_exit env ret d w route end in
      bound_path i policy tau own advance K origin first (expression_cells Q d w s poly tag ys 0) status /\
      (status <> Normal CNext -> exists answer, status = cache_answer answer /\
        (early_value answer \/ exists e, answer = Thrown e)) /\
      (status = Normal CNext ->
        exists ix U full t D' m' vt' B' tree' X' mx' xt' C' mc' ct',
          NativeKernelLinear.builder_at Q a ds limits G budget U /\
          accounted U /\ value_growth 0 prior U /\ fits_index ix /\
          NativeKernelLinear.eventually (fun fuel =>
            Linear.variable (signature_of ds) (body_of ds) G (S (max_term_depth limits)) fuel St w s fs) (U,ix) /\
          ys = insert_at (NativeKernelLinear.below_count ix rs) (ix,operand_amount route w cf) rs /\
          natural_table T_terms full tc 0 t (map fst ys) /\ holds_terms (memory (blocks full)) t ys /\
          progress_at ds limits G prior w s (fst poly) (S j) U
            (ts ++ [(ix,Linear.centered w cf)])
            (insert_at (NativeKernelLinear.below_count ix rs) (ix,Linear.centered w cf) rs) /\
          variable_link a Q D' m' slot gen vt' /\ table_in (memory B') cq gq tree' /\
          NativeCxxLogic.below (next B') (memory B') /\
          fetch Q (divisions_field a) = Some (map_value T_divisions (rows tree')) /\
          cache_link a Q X' mx' xc xg xt' /\ range_link a Q C' mc' rc rg ct')).
Proof.
  intros i origin first own K n a term ty f key d ret w s poly
    ds limits G budget prior slot gen cq gq A method part xc xg rc rg
    base prefix sigma h M c cmd j g rs route St fs cf ts v
    D m vt B tree X mx xt C mc ct R tc donor N env p k b call site point
    Ow Fit Below Builder Account Past Read Poly Pos Ty Away OK
    Vars Table Low Div Cache Ranges Natural Held Prior Run At Text.
  destruct (NativeKernelLinearMembers.builder_cell ds limits G M a budget St Builder) as [old Look].
  pose proof (Below _ _ Look) as Early.
  destruct (proj1 (local_tables a M d w s poly g rs Early)) as (CacheN & RangeN & VarN & _ & DivN).
  destruct (expression_builder M a d ds limits G budget St ty w s poly g rs 0 Below Builder Ty)
    as [Model Get].
  assert (Item : fetch N p = Some (NativeKernelLinear.enc_monomial (fs,cf))).
  { refine (P.read_item _ _ _ _ _ _ _ _ _ Pos). unfold N,expression_cells.
    rewrite NativeCxxHeapLogic.lookup_cons_ne by lia. apply NativeCxxHeapLogic.lookup_cons_eq. }
  assert (Nonempty : fs <> []).
  { apply (NativeKernelLinearValueModel.read_monomial w s v fs cf). rewrite <- Read. eapply nth_error_In;exact Pos. }
  destruct (client_progress i origin prefix base sigma own h cmd K N c (fun _ => call) K (State N b)
    (Normal (RVal VUnit)) [] Run At Text) as (es & events & last & No & Free & Walk & Through & Seen).
  pose proof (follow_part _ _ _ _ _ _ Prior (physical_client _ _ _ Walk) (eq_trans Free (eq_sym No))) as Reached.
  assert (Later : S d < b).
  { refine (running_below _ _ _ _ _ _ _ _ Seen (S d) (Cell g (enc_expression rs 0)) _).
    exact (NativeCxxHeapLogic.lookup_cons_eq _ _ _). }
  destruct (factor_invoked i sigma own last k K N b a ty p ds limits G budget St prior w s
    poly j fs cf ts rs D m slot gen vt cq gq tree A B method part X mx xc xg xt C mc rc rg ct
    Ow Fit Seen Model Account Past Poly Pos Nonempty Get Away Item ltac:(change (d <> a);lia) OK
    (VarN _ _ _ _ _ Vars) Table Low (eq_trans DivN Div) (CacheN _ _ _ _ _ Cache) (RangeN _ _ _ _ _ Ranges))
    as [(plan & history & rho & entry & L & endc & answer & Path & Call & Back & Result & Links)|(dt & Nested)].
  2: { left. exists base,(prefix ++ es),sigma,last,M,b,j,g,rs,route,St,fs,cf,ts,B,tree,dt.
       split; [exact (NativeKernelLinearMembers.moved_refl _ _ _ _ _ _ _ Builder)|].
       split; [exact (conj eq_refl (conj eq_refl (conj eq_refl eq_refl)))|].
       split; [exact Reached|]. split; [exact Through|]. split; [exact Seen|]. split; [exact Later|].
       split; [exact Below|]. split; [exact Builder|]. split; [exact Account|]. split; [exact Past|].
       split; [exact Pos|]. split; [exact Nonempty|]. split; [exact Ty|]. split; [exact Away|].
       split; [exists R,tc,donor;exact (conj Natural Held)|].
       split; [exact Item|]. split; [change (d <> a);lia|exact Nested]. }
  pose proof (NativeKernelLinearSteps.residue_wide _ _ _ OK
    (proj1 (proj2 (proj2 (every_nth _ _ _ _ _ (proj1 (proj2 (proj2 Poly))) Pos))))) as Wide.
  destruct (factor_response i _ _ plan history rho own entry K M b n a term ty f key d w s poly g rs endc
    ret R tc donor fs j route cf ds limits G budget St prior ts L answer
    Ow Fit Below Builder Ty Away OK Later Pos Wide Natural Held Path Call Back Result)
    as (Q & Heap & Moved & Bound & Level & policy & tau & tag & ys & status & Exit & Bad & Done).
  right. exists Q. split; [exact Moved|]. split; [exact Bound|]. split; [exact Level|].
  eexists. exists tau,tag,ys,status. split.
  - exact (join_terms _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reached Through Exit).
  - split; [exact Bad|]. intro Next.
    destruct (Done Next) as (ix & U & full & t & Eq & New & Good & _ & Total & Small & Event &
      Rows & Header & Kept & Progress).
    destruct (Links ix Eq) as (D' & m' & vt' & B' & tree' & dt & ver & X' & mx' & xt' &
      C' & mc' & ct' & Carry & Cache' & Range').
    destruct (carried_tables _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Carry) as
      (Var & T & Bl & Field).
    rewrite Heap in Var,Field,Cache',Range'.
    destruct (proj2 (local_tables a Q d w s poly g rs Early)) as (CX & CR & CV & _ & CD).
    exists ix,U,full,t,D',m',vt',B',tree',X',mx',xt',C',mc',ct'.
    split; [exact New|]. split; [exact Good|]. split; [exact Total|]. split; [exact Small|].
    split; [exact Event|]. split; [exact Rows|]. split; [exact Header|]. split; [exact Kept|].
    split; [exact Progress|]. split; [exact (CV _ _ _ _ _ Var)|]. split; [exact T|]. split; [exact Bl|].
    exact (conj (eq_trans CD Field) (conj (CX _ _ _ _ _ Cache') (CR _ _ _ _ _ Range'))).
Qed.
