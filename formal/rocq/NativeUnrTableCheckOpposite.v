From Stdlib Require Import Sorting.Sorted List String Bool ZArith Arith Lia Sorting.Permutation.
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
  NativeUnrTableSubtractBridge NativeUnrTableClientPath NativeUnrTableRegistrationConstrain.
From CppL Require Import NativeUnrTableSubtractReference NativeUnrTableSubtractDispatch NativeUnrTableRangeSteps NativeUnrTableSubtractResult
  NativeUnrTableSubtractLoop NativeUnrTableCoefficients NativeUnrTableCombination NativeUnrTableAccumulate NativeUnrTableConstant NativeUnrTableSumExit
  NativeUnrTableCombineRows NativeUnrTableIndexGuard NativeUnrTableIteration NativeUnrTableScaleText NativeUnrTableZeroScan NativeUnrTableSumLoop.
From CppL Require NativeKernelContradiction NativeUnrTableRegistrationRange.
From CppL Require Import NativeKernelCertificate NativeArithmeticCertificate Certificate.
Import BodySteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.

From CppL Require Import NativeUnrTableContradiction NativeUnrTablePathGuard NativeUnrTableBuildOperand
  NativeUnrTableExecution NativeUnrTableBuildSystemCall.
From CppL Require Import NativeKernelContradiction NativeUnrTableCheckSum.
From CppL Require NativeKernelRefutes.
Local Opaque NativeUnrMarks.iterator_here NativeUnrMarks.table_here NativeUnrMarks.declared_class
  NativeUnrMarks.table_entry NativeUnrMarks.given_here NativeCxxInteger.convert.
From CppL Require Import NativeUnrTableRouting NativeUnrTablePicks NativeUnrTableOrigin NativeUnrTableAlive
  NativeUnrTableReceivers NativeUnrTableOwnership
  NativeUnrTableRevisit NativeUnrTableBuilderFrame NativeUnrTableRowAccess NativeUnrTableSumRequest
  NativeUnrTableSumCalls NativeUnrTableBufferFrame NativeUnrTableSecured NativeUnrTableStorage.
From CppL Require NativeUnrTablePathSingleton.
Local Abbreviation runs := (walk point event stepP).
Local Abbreviation src own h := (NativeUnrBufferMachine.view NativeUnrBufferSource.kernel_anatomy own h).
Local Abbreviation on_client y p := (exists site, snd (A.active (fst (snd y))) = AtClient site p).
From CppL Require Import NativeUnrTableCheckDescend NativeUnrTableCheckCases.
From CppL Require Import NativeUnrTableBuildBoundsReturn NativeUnrTablePathConvertScope.
From CppL Require NativeCxxFrames NativeKernelLogic.
From CppL Require Import NativeUnrTablePathWrapPush.
From CppL Require Import NativeUnrTableFinishText.
From CppL Require Import NativeUnrTableCheckSplit.

Definition opposite_parts := Eval vm_compute in
  match snd split_loop_and_tail with
  | SSeq _ (SSeq (SForRange _ _ _ body) tail) => (body,tail)
  | _ => (SSkip,SSkip) end.
Definition opposite_env a q n b :=
  ("opposite",LObj (RClass C_LinearConstraint) (at_cell b)) :: form_environment a q n.
Definition opposite_body a q n b donor :=
  NativeUnrSource.declare_names kernel_layout checker_scope (TyRef (TyConst TyAuto))
    ["variable";"coefficient"] (RLoc donor) (opposite_env a q n b)
    (fun env => combine_run sum_kind None env (fst opposite_parts) (fun _ => done CNext)).
Definition after_opposite a q n b :=
  combine_run sum_kind None (opposite_env a q n b) (snd opposite_parts) (fun _ => done CNext).
Definition opposite_end a q n ctl := Leave (split_end a q n ctl).
Definition opposite_next a q n b ctl :=
  (match ctl with CNext => after_opposite a q n b | _ => done ctl end) (opposite_end a q n).
Definition opposite_frames n b k K := Automatic b :: form_frame n k K.
Definition opposite_store M b g ts c : NativeCxxLogic.heap :=
  (b,Cell g (enc_constraint {|terms:=ts;constant:=c|}))::M.
Definition opposite_each a q n b ps :=
  NativeUnrLibrary.for_each ps (opposite_body a q n b) (opposite_next a q n b).

Lemma opposite_begin : forall E M n d p g ts c a q k K b,
  let N := with_form M n d p g ts c in
  let fresh := opposite_store N b 0 [] 0%Z in
  let terms := NativeCxxValue.member (at_cell (form_address n)) F_terms in
  let ps := visits terms g 0 (List.length ts) in
  form_address n < b -> rows_fit ts ->
  Forall2 (term_source b N) ps ts /\
  passage E [] (Running (after_form a q n (split_end a q n)) (form_frame n k K) (State N b))
    (Running (opposite_each a q n b ps) (opposite_frames n b k K) (State fresh (S b))).
Proof.
  intros * Bound All. set (cl := Cell g (enc_constraint {|Certificate.terms:=ts;constant:=c|})).
  assert (At : lookup (form_address n) N = Some cl)
    by (unfold N,with_form;rewrite NativeCxxHeapLogic.lookup_cons_eq;reflexivity).
  pose proof (NativeCxxLogic.fetch_member _ _ F_terms _ (row_vector ts)
    (NativeCxxHeapLogic.fetch_cell _ _ _ _ At) eq_refl) as Get.
  split.
  { apply (term_visits b N terms cl ts);[change (form_address n <> b);lia|
      exact At|exact Get|exact All|intros;assumption]. }
  expose_source. apply pass_begin. expose_source.
  change (NativeUnrMarks.table_here NativeUnrRun.kernel_marks _ _) with false. expose_source.
  eapply pass_load;[cbn [memory born next];rewrite NativeCxxLogic.fetch_there by
    (cbn [root NativeCxxValue.member at_cell];lia);exact Get|reflexivity|reflexivity|expose_source].
  eapply pass_part;[cbn [memory born next root NativeCxxValue.member at_cell];
    rewrite NativeCxxHeapLogic.lookup_cons_ne by lia;exact At|reflexivity|].
  cbn [row_vector]. rewrite length_map. apply resting.
Qed.

Lemma opposite_wide : forall y, NativeKernelObjects.fits_wide (-y) ->
  NativeCxxInteger.negate (KI 128) y = Some (KI 128,(-y)%Z).
Proof.
  intros y Safe. change (NativeCxxInteger.represent (KI 128) (-y) = Some (KI 128,(-y)%Z)).
  unfold NativeCxxInteger.represent. now rewrite (proj2 (NativeKernelLinear.wide_in_kind (-y)) Safe).
Qed.

Lemma opposite_row : forall E M n d p gain ts c a q k K b row g xs f w y ret,
  let N := with_form M n d p gain ts c in
  let src := opposite_store N b g xs 0%Z in
  let F := opposite_frames n b k K in
  term_source b N row (w,y) -> NativeKernelObjects.fits_wide (-y) ->
  passage E [(S f,0,add_pair xs)]
    (Running (opposite_body a q n b row ret) F (State src f))
    (match serve E (S f) 0 (add_pair xs) with
    | Some e => ends k K (State M (S (S f))) (Thrown e)
    | None => Running (ret CNext) F
        (State (opposite_store N b (S g) (xs ++ [(w,(-y)%Z)]) 0%Z) (S (S f)))
    end).
Proof.
  intros * (Away & Get & W & Y) Safe. cbn [fst snd] in W,Y.
  assert (Read : fetch src row = Some (enc_row (KI 128) (w,y))).
  { unfold src,opposite_store. rewrite NativeCxxLogic.fetch_there by exact Away. exact Get. }
  pose proof (NativeCxxLogic.fetch_member _ _ F_first _ (V_index w) Read eq_refl) as Var.
  pose proof (NativeCxxLogic.fetch_member _ _ F_second _ (V_wide y) Read eq_refl) as Coeff.
  expose_source. eapply pass_load;[exact Read|reflexivity|reflexivity|expose_source].
  apply pass_order. intro ticket. binary_arguments; expose_source.
  eapply pass_load;[exact Coeff|reflexivity|reflexivity|expose_source].
  rewrite (opposite_wide _ Safe).
  expose_source. change (NativeUnrMarks.table_here NativeUnrRun.kernel_marks _ _) with false. expose_source.
  set (t := RPair (RInt (KU 32)) (RInt (KI 128))).
  assert (Root : fetch src (at_cell b) = Some (enc_constraint {|terms:=xs;constant:=0%Z|}))
    by exact (NativeCxxLogic.fetch_here _ _ _ [] _).
  eapply pass_load with (v:=VVec t (map (enc_row (KI 128)) xs)).
  { exact (NativeCxxLogic.fetch_member _ _ F_terms _ _ Root eq_refl). }
  { reflexivity. } { reflexivity. }
  expose_source. rewrite length_map. refine (pass_acquire E _ _ _ _ [] _ _).
  cbn [tick next]. unfold add_pair. fold t.
  destruct (serve E (S f) 0 [Append t (S (List.length xs))]) as [err|].
  - do 4 apply pass_drop. split_unwind. apply resting.
  - expose_source. eapply pass_load;[exact Var|reflexivity|reflexivity|expose_source].
    rewrite (NativeKernelLinearMembers.convert_index _ W),
      (NativeCxxInteger.convert_in_kind _ _ (proj2 (NativeKernelLinear.wide_in_kind (-y)) Safe)).
    assert (Put : assign true src (NativeCxxValue.member (at_cell b) F_terms)
        (VVec t (map (enc_row (KI 128)) xs ++ [VPair (V_index w) (V_wide (-y))])) =
       Some (opposite_store N b (S g) (xs ++ [(w,(-y)%Z)]) 0%Z)).
    { unfold src,opposite_store,enc_constraint. cbn [Certificate.terms].
      rewrite map_app. apply NativeCxxLogic.assign_here. reflexivity. }
    eapply pass_write;[exact Root|reflexivity|exact Put|expose_source]. apply resting.
Qed.

Definition opposite_terms (ts:list (nat * Z)) := map (fun vc => (fst vc,(-snd vc)%Z)) ts.

Lemma opposite_loop : forall E M n d p gain ts c a q k K b,
  let N := with_form M n d p gain ts c in
  let F := opposite_frames n b k K in
  n < b ->
  forall rest ps g xs f,
  let start := Running (opposite_each a q n b ps) F (State (opposite_store N b g xs 0%Z) f) in
  Forall2 (term_source b N) ps rest -> split_fits rest -> b < f ->
  split_failure E start M n k K \/
  (exists rs gen h, b < h /\ passage E rs start
    (Running (after_opposite a q n b (opposite_end a q n)) F
      (State (opposite_store N b gen (xs ++ opposite_terms rest) 0%Z) h))).
Proof.
  intros * Bound. induction rest as [|[w y] rest IH]; intros ps g xs f start Sources Fits Clock.
  - inversion Sources;subst ps. right. exists [],g,f. split;[exact Clock|].
    cbn [opposite_terms map]. rewrite app_nil_r. apply resting.
  - inversion Sources as [|row vc tail later First More];subst ps vc later.
    unfold split_fits in Fits. apply NativeKernelObjects.every_forall in Fits.
    destruct (proj1 (Forall_cons_iff _ _ _) Fits) as [[W Y] Valid]. cbn [snd] in Y.
    set (cont := fun ctl => match ctl with
      | CBreak => done CNext
      | CReturn r => done (CReturn r)
      | CNext | CContinue => NativeUnrLibrary.for_each tail (opposite_body a q n b)
      end (opposite_next a q n b)).
    pose proof (opposite_row E M n d p gain ts c a q k K b row g xs f w y cont First
      ltac:(unfold NativeKernelObjects.fits_wide;lia)) as Step.
    destruct (serve E (S f) 0 (add_pair xs)) as [err|].
    { left. exists [(S f,0,add_pair xs)],(S (S f)),(Thrown err).
      split;[lia|]. split;[exact Step|intros;discriminate]. }
    destruct (IH tail (S g) (xs ++ [(w,(-y)%Z)]) (S (S f)) More
      ltac:(unfold split_fits;now apply NativeKernelObjects.every_forall) ltac:(lia))
      as [Bad|(rs & gen & h & Later & Run)].
    + left. exact (split_before _ _ _ _ _ _ _ _ Step Bad).
    + right. rewrite <- app_assoc in Run. eexists _,gen,h.
      split;[exact Later|exact (passage_join _ _ _ _ _ _ Step Run)].
Qed.

Lemma one_argument : forall dst,
  NativeUnrRun.kernel_enter 424 [RLoc dst;RVal (VInt (KI 32) 1)] =
  NativeUnrRun.kernel_enter 424 [RLoc dst;RVal (V_wide 1)].
Proof. intros. reflexivity. Qed.

Lemma add_one_literal : forall E M n dst N ok,
  table_path E 424 [RLoc dst;RVal (V_wide 1)] (State M n) [] (State N (S (S n)))
    (Normal (RVal (VBool ok))) ->
  table_path E 424 [RLoc dst;RVal (VInt (KI 32) 1)] (State M n) [] (State N (S (S n)))
    (Normal (RVal (VBool ok))).
Proof.
  intros * Run k K. apply pass_invoke;[reflexivity|]. rewrite one_argument.
  intros u. destruct (Run k K u) as (es & Steps & Price).
  cbn [ends] in Steps. inversion Steps as [|x e y fs z Local Step More];subst;try lia.
  specialize (Step 0).
  change (Some (Action Control,
    Running (NativeUnrRun.kernel_enter 424 [RLoc dst;RVal (V_wide 1)]) (Caller k :: K) (State M n))
    = Some (e,y)) in Step. injection Step as <- <-.
  exists fs. split;assumption.
Qed.

Definition before_split_calls := Eval vm_compute in match snd opposite_parts with
  SSeq _ (SSeq _ tail) => tail | _ => SSkip end.
Definition split_calls a q n b :=
  combine_run sum_kind None (opposite_env a q n b) before_split_calls (fun _ => done CNext)
    (opposite_end a q n).
Definition two_forms M n d p gain ts c b g :=
  opposite_store (with_form M n d p gain ts c) b g (opposite_terms ts) (-c + 1)%Z.

Lemma opposite_constant : forall E M n d p gain ts c a q k K b g f,
  let N := with_form M n d p gain ts c in
  let src := opposite_store N b g (opposite_terms ts) 0%Z in
  let F := opposite_frames n b k K in
  let dst := NativeCxxValue.member (at_cell b) F_constant in
  NativeCxxLogic.below n M -> form_address n < b -> b < f ->
  (-9223372036854775808 <= c < 9223372036854775808)%Z ->
  passage E [] (Running (after_opposite a q n b (opposite_end a q n)) F (State src f))
    (Running (split_calls a q n b) F (State (two_forms M n d p gain ts c b g) (S (S f)))).
Proof.
  intros E M n d p gain ts c a q k K b g f N src F dst Low Bound Later Constant.
  assert (Safe : NativeKernelObjects.fits_wide (-c)) by (unfold NativeKernelObjects.fits_wide;split;lia).
  assert (Plus : NativeKernelObjects.fits_wide (-c+1)) by (unfold NativeKernelObjects.fits_wide;split;lia).
  assert (Get : fetch src (at_cell (form_address n)) = Some (enc_constraint {|terms:=ts;constant:=c|})).
  { unfold src,opposite_store. rewrite NativeCxxLogic.fetch_there by (exact (Nat.lt_neq _ _ Bound)).
    exact (NativeCxxLogic.fetch_here _ _ _ [] _). }
  pose proof (NativeCxxLogic.fetch_member _ _ F_constant _ (V_wide c) Get eq_refl) as Read.
  assert (Root : fetch src (at_cell b) =
    Some (enc_constraint {|terms:=opposite_terms ts;constant:=0%Z|}))
    by exact (NativeCxxLogic.fetch_here _ _ _ [] _).
  pose proof (NativeCxxLogic.fetch_member _ _ F_constant _ (V_wide 0) Root eq_refl) as Dest.
  set (neg := opposite_store N b g (opposite_terms ts) (-c)%Z).
  assert (Put : assign false src dst (V_wide (-c)) = Some neg)
    by (apply NativeCxxLogic.assign_here;reflexivity).
  expose_source. eapply pass_load;[exact Read|reflexivity|reflexivity|expose_source].
  rewrite (opposite_wide _ Safe). expose_source.
  eapply pass_peek;[exact Dest|reflexivity|expose_source].
  rewrite (NativeCxxInteger.convert_in_kind _ _ (proj2 (NativeKernelLinear.wide_in_kind _) Safe)).
  eapply pass_write;[exact Root|reflexivity|exact Put|expose_source].
  assert (Below : NativeCxxLogic.below f neg).
  { unfold neg,opposite_store,N,with_form,with_pointer,depth_store.
    unfold form_address,split_address in Bound |- *.
    do 4 (apply NativeCxxLogic.below_cons;[|lia]).
    eapply NativeCxxLogic.below_later;[exact Low|lia]. }
  assert (Head : fetch neg (at_cell b) =
    Some (enc_constraint {|terms:=opposite_terms ts;constant:=(-c)%Z|}))
    by exact (NativeCxxLogic.fetch_here _ _ _ [] _).
  pose proof (NativeCxxLogic.fetch_member _ _ F_constant _ (V_wide (-c)) Head eq_refl) as Target.
  assert (Store : assign false neg dst (V_wide (NativeCxxInteger.convert (KI 128) (-c + 1))) =
    Some (two_forms M n d p gain ts c b g)).
  { rewrite (NativeCxxInteger.convert_in_kind _ _ (proj2 (NativeKernelLinear.wide_in_kind _) Plus)).
    apply NativeCxxLogic.assign_here. reflexivity. }
  pose proof (arithmetic_reference false E neg f dst _ (-c) (RVal (V_wide 1)) 1 _
    Below Head eq_refl Target eq_refl ltac:(unfold NativeKernelObjects.fits_wide;lia) Store) as Add.
  pose proof (add_one_literal E neg f dst _ _ Add) as Literal.
  lazymatch goal with |- passage _ _ (Running (Invoke ?id _ _) _ _) _ => change id with 424%positive end.
  refine (passage_join _ [] _ _ [] _ (Literal _ _) _).
  cbn [ends arithmetic]. rewrite (proj2 (NativeKernelLinear.wide_in_kind _) Plus).
  expose_source. apply resting.
Qed.

Theorem split_pair : forall E M n a q k K g ps pl act count d ts c l r sys v cc,
  let start := Running (after_limits a q n) (depth_frame n k K) (State (depth_store M n d) (S n)) in
  let m := {|terms:=ts;constant:=c|} in
  NativeCxxLogic.below n M ->
  lookup a M = Some (Cell g (checker_object ps pl act count)) -> a < n ->
  fetch M q = Some (enc_certificate (IntegerSplit ts c l r)) -> root q < n ->
  fetch M ps = Some v -> root ps < n -> system_object sys v -> system_fits sys ->
  fits_certificate (IntegerSplit ts c l r) -> lookup (root q) M = Some cc ->
  split_failure E start M n k K \/
  (increasing_vars ts (nvars sys) = true /\ constraint_fits m /\ constraint_fits (negate_plus_one m) /\
   exists rs gain b gen h, form_address n < b /\ b < h /\ passage E rs start
     (Running (split_calls a q n b) (opposite_frames n b k K)
       (State (two_forms M n d (split_slot q cc) gain ts c b gen) h))).
Proof.
  intros * Low Obj An Cert Qn Sys Ps Shape Fits Size At.
  destruct (split_form E M n a q k K g ps pl act count d ts c l r sys v cc
    Obj An Cert Qn Sys Ps Shape Fits Size At) as [Bad|(Inc & Rows & rs & gain & b & Bound & Begin)];
    [now left|].
  destruct Size as (Length & All & Constant & _).
  assert (Both : constraint_fits m /\ constraint_fits (negate_plus_one m)).
  { unfold constraint_fits,negate_plus_one,m. cbn [terms constant].
    change (-9223372036854775808 <= c < 9223372036854775808)%Z in Constant.
    apply NativeKernelObjects.every_forall in All. rewrite Forall_forall in All.
    split;rewrite ?length_map;split;[exact Length| |exact Length|];
      split;try solve [unfold NativeKernelObjects.fits_wide;lia];
      apply NativeKernelObjects.every_forall,Forall_forall;intros row InRows.
    - specialize (All _ InRows). destruct All as [X Y]. split;[exact X|]. unfold NativeKernelObjects.fits_wide.
      change (-9223372036854775808 <= snd row < 9223372036854775808)%Z in Y. lia.
    - apply in_map_iff in InRows as [vc [<- AtRow]]. destruct (All _ AtRow) as [X Y].
      cbn [fst snd]. split;[exact X|]. unfold NativeKernelObjects.fits_wide.
      change (-9223372036854775808 <= snd vc < 9223372036854775808)%Z in Y. lia. }
  assert (B : form_address n < b) by (unfold index_address in Bound;lia).
  set (p := split_slot q cc).
  destruct (opposite_begin E M n d p gain ts c a q k K b B (proj1 (proj2 (proj1 Both))))
    as [Sources Open].
  pose proof (passage_join _ _ _ _ _ _ Begin Open) as Head.
  destruct (opposite_loop E M n d p gain ts c a q k K b
    ltac:(unfold form_address,split_address in B;lia) ts _ 0 [] (S b) Sources All ltac:(lia))
    as [Fail|(events & gen & f & Later & Run)].
  - left. exact (split_before _ _ _ _ _ _ _ _ Head Fail).
  - right. split;[apply andb_true_intro;exact (conj Inc Rows)|].
    split;[exact (proj1 Both)|]. split;[exact (proj2 Both)|]. eexists _,gain,b,gen,(S (S f)).
    split;[exact B|]. split;[lia|].
    exact (passage_join _ _ _ _ _ _ Head (passage_join _ _ _ _ _ _ Run
      (opposite_constant E M n d p gain ts c a q k K b gen f Low B Later Constant))).
Qed.

Local Abbreviation marks := NativeUnrRun.kernel_marks.
Definition split_args a q n b (later : bool) :=
  let env := opposite_env a q n b in
  let args := [ECall (EId "std::move" []) [EId (if later then "opposite" else "form") []];
    EUn UDeref (EArrow (EId "split" []) (if later then "at_least_one" else "at_most_zero")); EId "depth" []] in
  NativeUnrSource.machine_prepared kernel_layout marks None 0
    (map argument_mode (combine
      [(false,Some (RClass C_LinearConstraint));(true,Some (RClass C_ArithmeticCertificate));
         (false,Some (RInt (KU 32)))] args))
    (NativeUnrSource.roles_in (NativeUnrSource.drops_self env)
      (NativeUnrSource.rests kernel_names kernel_global kernel_layout kernel_tables checker_scope env)
      (NativeUnrSource.eval kernel_names kernel_global kernel_layout kernel_tables marks checker_scope env) args).
Definition split_invoke a q n b later k :=
  Choose (fun digit => in_any_order digit (split_args a q n b later)
    (NativeUnrSource.call_member C_Checker 316 (RLoc (at_cell a))) k).

Definition split_return E a q n b k K ret :=
  let F := opposite_frames n b k K in
  exists second,
    (forall M f w, passage E []
      (Running (ret (RVal (VExp RUnit RStr true w))) F (State M f))
      (Running (split_invoke a q n b true second) F (State M (S f)))) /\
    (forall M f msg h1 h2 h3 h4,
      let bad := RVal (VExp RUnit RStr false (VStr msg)) in
      let N : NativeCxxLogic.heap := (b,h1)::(form_address n,h2)::(split_address n,h3)::(n,h4)::M in
      passage E [] (Running (ret bad) F (State N f)) (Running (k bad) K (State M (S f)))) /\
    forall ok z, let r := RVal (VExp RUnit RStr ok z) in
      second r = Leave (Leave (Leave (Leave (Return r)))).

Lemma split_call_site : forall E a q n b k K,
  exists ret, split_calls a q n b = split_invoke a q n b false ret /\
    split_return E a q n b k K ret.
Proof.
  intros. eexists. split;[reflexivity|].
  unfold split_return. eexists. split.
  { intros M t w. expose_source. apply pass_begin. expose_source.
    eapply pass_load;[exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source].
    apply pass_leave. expose_source. apply resting. }
  split;[|intros [] z;reflexivity].
  intros M t msg h1 h2 h3 h4. cbv zeta. expose_source. apply pass_begin. expose_source.
  eapply pass_load;[exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source].
  change (NativeUnrMarks.given_here marks _ _) with false. expose_source.
  eapply pass_load;[exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source].
  do 5 (apply pass_leave;expose_source). step_control. apply resting.
Qed.

Definition split_field p (later:bool) :=
  NativeCxxValue.member p (if later then F_at_least_one else F_at_most_zero).
Definition split_child p cc later := boxed_at (split_field p later) cc.

Lemma prepare_split : forall E M N n a q b p f k K cc d (later : bool) g ps pl act count m child,
  let donor := at_cell (if later then b else form_address n) in
  fetch M donor = Some (enc_constraint m) -> assign false M donor VMoved = Some N ->
  (forall H, H = M \/ H = N ->
    fetch H (at_cell (split_address n)) = Some (VPtr (Some p)) /\
    fetch H (split_field p later) = Some (box (enc_certificate child)) /\
    lookup (root p) H = Some cc /\ fetch H (at_cell n) = Some (V_index d)) ->
  (Z.of_nat d < 4294967296)%Z -> lookup a N = Some (Cell g (checker_object ps pl act count)) ->
  passage E [] (Running (split_invoke a q n b later k) K (State M f))
    (Running (descend_call a m (split_child p cc later) d k) K (State N (S f))).
Proof.
  intros * Get Move Frame D Obj.
  set (fn := NativeUnrSource.call_member C_Checker 316 (RLoc (at_cell a))).
  set (address := split_child p cc later).
  refine (passage_join E [] _
    (ends (fun v => fn [v;RLoc (split_child p cc later);RVal (V_index d)] k) K
      (State N (S f)) (Normal (RVal (enc_constraint m)))) [] _ _ _).
  2: { cbn [ends]. unfold fn. expose_source.
       eapply pass_peek;[exact (NativeCxxHeapLogic.fetch_cell _ _ _ _ Obj)|reflexivity|expose_source]. apply resting. }
  destruct later; unfold split_invoke; eapply (prepared_argument E M N f (S f) [] _ _ _
    (Normal (RVal (enc_constraint m))) (RLoc address) (RVal (V_index d)) _ fn k K).
  2,3,5,6: intros H j Or c;destruct (Frame H Or) as (Ptr & Box & At & Depth);expose_source.
  2,4: do 2 (eapply pass_load;[exact Ptr|reflexivity|reflexivity|expose_source]);
    eapply pass_load;[exact Box|reflexivity|reflexivity|expose_source];
    exact (pass_box E H j _ cc _ c K Box At).
  2,3: eapply pass_load;[exact Depth|reflexivity|reflexivity|expose_source];
    rewrite NativeCxxInteger.convert_in_kind by (apply andb_true_iff;split;[apply Z.leb_le;lia|apply Z.ltb_lt;exact D]);
    apply resting.
  all: intro c;expose_source;
    eapply pass_load;[exact Get|reflexivity|reflexivity|expose_source];
    eapply pass_write;[exact Get|reflexivity|exact Move|expose_source];apply resting.
Qed.

Definition form_slots M n d p gain addr gen x y : NativeCxxLogic.heap :=
  (addr,Cell gen y)::(form_address n,Cell gain x)::with_pointer M n d p.
Definition before_move M n d p gain addr gen m (later:bool) :=
  form_slots M n d p gain addr gen (if later then VMoved else enc_constraint m)
    (enc_constraint (negate_plus_one m)).
Definition after_move M n d p gain addr gen m (later:bool) :=
  form_slots M n d p gain addr gen VMoved
    (if later then VMoved else enc_constraint (negate_plus_one m)).

Lemma update_slots : forall M n d p gain addr gen x y a cell,
  a < n -> form_address n < addr ->
  update a cell (form_slots M n d p gain addr gen x y) =
  form_slots (update a cell M) n d p gain addr gen x y.
Proof.
  intros * Low Bound. unfold form_slots,with_pointer,depth_store.
  unfold form_address,split_address in Bound |- *.
  do 4 rewrite NativeCxxHeapLogic.update_cons_ne by lia. reflexivity.
Qed.

Lemma one_split_with_result (concrete : bool) : forall i init es z pre post x tau own h from K0 M0 f0 prior b0 st0
    ts c l r q cc ps gain addr gen M n d a g pl act nodes L sys v f k K (later : bool) R b s u rho cmd J held mem rs,
  let cert := if later then r else l in let m0 := {|terms:=ts;constant:=c|} in
  let m := if later then negate_plus_one m0 else m0 in let p := split_slot q cc in
  let before := before_move M n d p gain addr gen m0 later in
  let N := after_move M n d p gain addr gen m0 later in
  let first := response_point (actual i) tau own h from K0 prior 0 in
  let dest := at_host i rho held mem cmd J in
  let start := ends from K0 (State M0 f0) prior in
  forall base,
  descents_with_result concrete i init es z cert ->
  es = pre ++ post -> runs (initial i init) pre x -> runs x post z ->
  snd x = (A.outside b0 st0 first,0) -> client_at i first (tau,start) ->
  z = (R,(A.Point (b,AtClient s dest) dest [] u,0)) -> at_table dest = true ->
  NativeCxxLogic.extends base M -> NativeCxxLogic.below a base -> a < n ->
  lookup a M = Some (Cell g (checker_object ps pl act nodes)) ->
  fetch base ps = Some v -> system_object sys v -> system_fits sys ->
  fetch base pl = Some (enc_limits L) -> limits_fit L ->
  fetch base q = Some (enc_certificate (IntegerSplit ts c l r)) -> fits_certificate cert ->
  lookup (root q) base = Some cc -> form_address n < addr ->
  constraint_fits m -> every constraint_fits act ->
  nodes <= max_certificate_nodes L -> (Z.of_nat d < 4294967296)%Z ->
  passage (actual i) rs start (Running (split_invoke a q n addr later k) K (State before f)) ->
  checker_return_with_result concrete i tau own x post z k K N f a ps pl act L sys (act ++ [m]) cert \/
  NativeUnrTableSumCalls.checker_request concrete i init (List.length es) (fst R) cmd (src held mem).
Proof.
  intros * Branch Split Start Tail Last Here End Table Ext Below An Obj Sys Shape System Limits Fits
    Cert Size At Bound Good Valid Count Depth Begin.
  assert (Extend : forall x y, NativeCxxLogic.extends base (form_slots M n d p gain addr gen x y)).
  { intros. unfold form_slots,with_pointer,depth_store. unfold form_address,split_address in Bound |- *.
    do 4 (eapply NativeCxxLogic.extends_cons;[|exact Below|lia]). exact Ext. }
  assert (Chk : lookup a N = Some (Cell g (checker_object ps pl act nodes))).
  { unfold N,after_move,form_slots,with_pointer,depth_store. unfold form_address,split_address in Bound |- *.
    do 4 rewrite NativeCxxHeapLogic.lookup_cons_ne by lia. exact Obj. }
  pose proof (NativeCxxLogic.fetch_member _ _ F_node _ (VAlt 1 (split_value ts c l r)) Cert eq_refl) as Node.
  assert (SplitAt : fetch base p = Some (split_value ts c l r)).
  { exact (NativeCxxLogic.fetch_extend _ (NativeCxxValue.member q F_node) (PAlt 1) _ _ _ At Node eq_refl). }
  assert (Box : fetch base (split_field p later) = Some (box (enc_certificate cert))).
  { unfold split_field,cert. destruct later; (eapply NativeCxxLogic.fetch_member;[exact SplitAt|reflexivity]). }
  set (child := split_child p cc later).
  assert (Sub : fetch base child = Some (enc_certificate cert)).
  { pose proof (NativeCxxLogic.fetch_member _ _ F_own _ (VUniq (Some (enc_certificate cert))) Box eq_refl) as Owner.
    exact (NativeCxxLogic.fetch_extend _ (NativeCxxValue.member (split_field p later) F_own) POwn _ _ _ At Owner eq_refl). }
  assert (Side : forall x y,
    let H := form_slots M n d p gain addr gen x y in
    fetch H (at_cell (split_address n)) = Some (VPtr (Some p)) /\
    fetch H (split_field p later) = Some (box (enc_certificate cert)) /\
    lookup (root p) H = Some cc /\ fetch H (at_cell n) = Some (V_index d)).
  { intros x0 y0 H. split.
    - unfold H,form_slots. do 2 rewrite NativeCxxLogic.fetch_there by
        (cbn [root at_cell];unfold form_address in Bound |- *;lia).
      exact (NativeCxxLogic.fetch_here _ _ _ [] _).
    - split;[exact (NativeCxxLogic.fetch_extends _ _ _ _ Box (Extend _ _))|].
      split;[exact (Extend _ _ _ _ At)|].
      unfold H,form_slots,with_pointer. do 3 rewrite NativeCxxLogic.fetch_there by
        (cbn [root at_cell];unfold form_address,split_address in Bound |- *;lia).
      exact (NativeCxxLogic.fetch_here _ _ _ [] _). }
  assert (Prepare : passage (actual i) [] (Running (split_invoke a q n addr later k) K (State before f))
    (Running (descend_call a m child d k) K (State N (S f)))).
  { apply (prepare_split _ _ _ _ _ _ _ _ _ _ _ _ _ _ g ps pl act nodes m cert);[| | |exact Depth|exact Chk].
    - unfold before,before_move,m. destruct later.
      + exact (NativeCxxLogic.fetch_here _ _ _ [] _).
      + unfold form_slots. rewrite NativeCxxLogic.fetch_there by exact (Nat.lt_neq _ _ Bound).
        exact (NativeCxxLogic.fetch_here _ _ _ [] _).
    - unfold before,N,before_move,after_move,form_slots. destruct later.
      + apply NativeCxxLogic.assign_here. reflexivity.
      + apply NativeCxxLogic.assign_there;[exact (Nat.lt_neq _ _ Bound)|].
        apply NativeCxxLogic.assign_here. reflexivity.
    - intros H [-> | ->];apply Side. }
  exact (follow_descent_with_result concrete i init es z pre post x tau own h from K0 M0 f0 prior b0 st0
    N f (S f) a child g ps pl act nodes L sys v m d cert k K R b s u rho cmd J held mem
    (rs ++ []) base Branch Split Start Tail Last Here End Table (Extend _ _) Below Chk Sys Shape System
    Limits Fits Sub Size Valid Good Count Depth (Nat.lt_succ_diag_r _) (passage_join _ _ _ _ _ _ Begin Prepare)).
Qed.

Lemma one_split : forall i init es z pre post x tau own h from K0 M0 f0 prior b0 st0
    ts c l r q cc ps gain addr gen M n d a g pl act nodes L sys v f k K (later : bool) R b s u rho cmd J held mem rs,
  let cert := if later then r else l in let m0 := {|terms:=ts;constant:=c|} in
  let m := if later then negate_plus_one m0 else m0 in let p := split_slot q cc in
  let before := before_move M n d p gain addr gen m0 later in
  let N := after_move M n d p gain addr gen m0 later in
  let first := response_point (actual i) tau own h from K0 prior 0 in
  let dest := at_host i rho held mem cmd J in
  let start := ends from K0 (State M0 f0) prior in
  forall base,
  descents i init es z cert ->
  es = pre ++ post -> runs (initial i init) pre x -> runs x post z ->
  snd x = (A.outside b0 st0 first,0) -> client_at i first (tau,start) ->
  z = (R,(A.Point (b,AtClient s dest) dest [] u,0)) -> at_table dest = true ->
  NativeCxxLogic.extends base M -> NativeCxxLogic.below a base -> a < n ->
  lookup a M = Some (Cell g (checker_object ps pl act nodes)) ->
  fetch base ps = Some v -> system_object sys v -> system_fits sys ->
  fetch base pl = Some (enc_limits L) -> limits_fit L ->
  fetch base q = Some (enc_certificate (IntegerSplit ts c l r)) -> fits_certificate cert ->
  lookup (root q) base = Some cc -> form_address n < addr ->
  constraint_fits m -> every constraint_fits act ->
  nodes <= max_certificate_nodes L -> (Z.of_nat d < 4294967296)%Z ->
  passage (actual i) rs start (Running (split_invoke a q n addr later k) K (State before f)) ->
  checker_return i tau own x post z k K N f a ps pl act L sys (act ++ [m]) cert \/
  row_origin i init (List.length es) (fst R) cmd (src held mem).
Proof. exact (one_split_with_result false). Qed.

Theorem split_checks_with_result (concrete : bool) : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  forall ts coeff l r, descents_with_result concrete i init es z l -> descents_with_result concrete i init es z r ->
  check_invocations_with_result concrete i init es z (IntegerSplit ts coeff l r).
Proof.
  intros * Ready Ow Fit Earlier ts coeff l r Left Right.
  intros pre post x tau own h k K M0 a q g ps pl act nodes L kind d sys v R b s u rho cmd J held mem
    c first n M dest Split Start Here Tail End Table Ext Below Obj Sys Shape System Limits Fits Cert
    Size Valid Len Count Safe.
  set (proof := IntegerSplit ts coeff l r).
  set (N := counted_store M a g ps pl act nodes).
  assert (Call : calling (snd z) = Some dest).
  { rewrite End. change ((if at_table dest then Some dest else None) = Some dest). now rewrite Table. }
  destruct (recursive_limits_with_result concrete _ _ _ _ Ready Ow Fit Earlier pre post x tau own h k K M0 a q g ps pl act
    nodes L kind d sys proof dest Split Start Here Tail Call Ext Below Obj Limits Fits Cert Count Safe)
    as [Early|(flag & st & Frame & Seen & An & Room & Kept & Lookup & Begin)];[now left|].

  assert (Boxes : exists cc, lookup (root q) M0 = Some cc).
  { unfold fetch in Cert. destruct (lookup (root q) M0);[eexists;reflexivity|discriminate]. }
  assert (SystemAt : exists cs, lookup (root ps) M0 = Some cs).
  { unfold fetch in Sys. destruct (lookup (root ps) M0);[eexists;reflexivity|discriminate]. }
  destruct Boxes as (cc & At). destruct SystemAt as (cs & Entry).
  assert (Low : NativeCxxLogic.below n N).
  { apply NativeCxxHeapLogic.below_update. exact (running_below i tau own h c K M n Seen). }
  destruct (split_pair (actual i) N n a q k K g ps pl act (S nodes) d ts coeff l r sys v cc Low Lookup An
    (NativeCxxLogic.fetch_extends _ _ _ _ Cert Kept) (Nat.lt_trans _ _ _ (Below _ _ At) An)
    (NativeCxxLogic.fetch_extends _ _ _ _ Sys Kept) (Nat.lt_trans _ _ _ (Below _ _ Entry) An)
    Shape System Size (Kept _ _ At))
    as [(rs & f & answer & Grew & Skip & Fail)|
        (Inc & FirstGood & SecondGood & rs & gain & addr & gen & time & Bound & Later & Pair)].
  { left. destruct (before_request i tau own h (fun _ => c) K M n (Normal (RVal VUnit)) x flag st post z
      dest rs k K N f answer Frame Tail Call Seen (passage_join _ [] _ _ _ _ Begin Skip))
      as (events & w & rest & out & Cut & Trace & After & Point & Done).
    exists events,w,rest,out,f,answer,(Cell g (checker_object ps pl act (S nodes))).
    split;[exact Cut|]. split;[exact Trace|]. split;[exact After|]. split;[exact Point|].
    split;[exact Done|]. split;[exact Grew|]. intros y Eq. split.
    - exists g,(S nodes). exact (conj eq_refl Room).
    - right. exact (Fail y Eq). }
  destruct Size as (_ & _ & _ & SizeL & SizeR).
  set (F := opposite_frames n addr k K).
  set (form := {|terms:=ts;constant:=coeff|}).
  set (slots := fun later base => after_move base n d (split_slot q cc) gain addr gen form later).
  destruct (split_call_site (actual i) a q n addr k K) as (ret & Site & second & Next & Bad & Back).
  rewrite Site in Pair.
  destruct (one_split_with_result concrete i init es z pre post x tau own h (fun _ => c) K M n (Normal (RVal VUnit)) flag st
    ts coeff l r q cc ps gain addr gen N n d a g pl act (S nodes) L sys v time ret F false
    R b s u rho cmd J held mem rs M0 Left Split Start Tail Frame Seen End Table Kept Below An Lookup Sys Shape
    System Limits Fits Cert SizeL At Bound FirstGood Valid Room Safe (passage_join _ [] _ _ _ _ Begin Pair))
    as [(fs & y & rest & out & f & answer & cl & Cut & Head & Rest & (arm & name & Last) & Done & Grew & Answer)
       |Read];[|now right].
  unfold after_move,N,counted_store in Done.
  rewrite (update_slots _ _ _ _ _ _ _ _ _ _ _ An Bound),NativeCxxHeapLogic.update_update in Done.
  pose proof (return_after_branch_with_result concrete i tau own x post z k K M n a ps pl act L sys proof dest F
    (slots false) Call) as Close.
  assert (Went : n < f) by (unfold form_address,split_address in Bound;lia).
  destruct answer as [rv0|e].
  2: { left. apply (Close fs y rest out f (Thrown e) cl arm name ret f Cut Head Rest Last Done Went).
       - intros;discriminate.
       - do 4 apply pass_drop. split_unwind. apply resting. }
  destruct (Answer _ eq_refl) as [Cell0 [(w & -> & Refuted)|(msg & ->)]].
  2: { left. apply (Close fs y rest out f _ cl arm name ret (S f) Cut Head Rest Last Done ltac:(lia)).
       - intros val Eq. injection Eq as <-. split;[exact Cell0|right;now exists msg].
       - apply Bad. }
  destruct Cell0 as (g0 & used & -> & Limit).
  set (B := update a (Cell g0 (checker_object ps pl act used)) M).
  assert (Ext' : NativeCxxLogic.extends M0 B).
  { unfold B. exact (NativeCxxFrames.extends_update _ _ _ _ _ _ Ext Below (le_n _) Obj). }
  assert (Obj' : lookup a B = Some (Cell g0 (checker_object ps pl act used)))
    by exact (NativeCxxHeapLogic.lookup_update_same _ _ _ _ Obj).
  destruct (one_split_with_result concrete i init es z (pre ++ fs) rest y tau own out ret F (slots false B) f
    (Normal (RVal (VExp RUnit RStr true w))) arm name ts coeff l r q cc ps gain addr gen B n d a g0 pl act
    used L sys v (S f) second F true R b s u rho cmd J held mem [] M0 Right
    ltac:(now rewrite Split,Cut,app_assoc) (routed_join _ _ _ _ _ Start Head) Rest Last Done End Table
    Ext' Below An Obj' Sys Shape System Limits Fits Cert SizeR At Bound SecondGood Valid Limit Safe
    (Next (slots false B) f w))
    as [(events & m & suffix & final & t & result & cell & Parts & Trace & After &
      (flag' & st' & Last') & Ended & Grew' & Value)|Read];[|now right].
  unfold after_move,B in Ended.
  rewrite (update_slots _ _ _ _ _ _ _ _ _ _ _ An Bound),NativeCxxHeapLogic.update_update in Ended.
  pose proof (return_after_branch_with_result concrete i tau own x post z k K M n a ps pl act L sys proof dest F
    (slots true) Call) as Finish.
  left. apply (Finish (fs ++ events) m suffix final t result cell flag' st' second t
    ltac:(now rewrite Cut,Parts,app_assoc) (routed_join _ _ _ _ _ Head Trace) After Last' Ended ltac:(lia)).
  - intros val Eq. destruct (Value val Eq) as [Ok [(w' & -> & Second)|(msg & ->)]].
    + split;[exact Ok|left;exists w';split;[reflexivity|]].
      exact (returned_by_right _ _ _ _ _ _ (refutes_split sys act ts coeff l r Inc) Refuted Second).
    + split;[exact Ok|right;now exists msg].
  - destruct result as [val|e].
    + destruct (proj2 (Value val eq_refl)) as [(w' & -> & _)|(msg & ->)];cbn [ends];
        rewrite Back;do 4 apply pass_leave;step_control;apply resting.
    + do 4 apply pass_drop. split_unwind. apply resting.
Qed.

Theorem split_checks : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  forall ts coeff l r, descents i init es z l -> descents i init es z r ->
  check_invocations i init es z (IntegerSplit ts coeff l r).
Proof. exact (split_checks_with_result false). Qed.

Theorem checking_cases_with_result (concrete : bool) : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall cert, check_invocations_with_result concrete i init es z cert.
Proof.
  intros * Ready Ow Fit Earlier Prior.
  exact (by_certificate_with_result concrete i init es z Ready Ow Fit Earlier Prior
    (split_checks_with_result concrete _ _ _ _ Ready Ow Fit Earlier)
    (disjunction_checks_with_result concrete _ _ _ _ Ready Ow Fit Earlier)).
Qed.

Theorem checking_cases : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall cert, check_invocations i init es z cert.
Proof. exact (checking_cases_with_result false). Qed.
