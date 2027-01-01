(* Open the marked conversion call before evaluating its source term. *)
From Stdlib Require Import List String Bool ZArith Arith Lia Sorting.Sorted Permutation.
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
  NativeCxxOrderBridge NativeKernelCheckRefinement Normalize.
From CppL Require Import NativeUnrTablePathBorrow NativeUnrTablePathCoverage NativeUnrTablePathState.
From CppL Require Import NativeUnrTablePathProduct NativeUnrTableRegistrationReads NativeUnrTableRegistrationRange.
From CppL Require NativeUnrTablePathValue NativeKernelLinearVariable NativeKernelLinearLevels NativeKernelLinearSteps
  NativeKernelLinearValueModel NativeKernelLinearConversion.
From CppL Require Import NativeUnrTablePathConversion NativeUnrTableRangeSteps NativeUnrTablePathSingleton
  NativeUnrTablePathReturn NativeUnrTablePathRank NativeUnrTablePathGuard.
From CppL Require NativeCxxOrder NativeUnrOrder Typing NativeUnrTableClientCalls.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).

Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Definition host_walk := walk NativeUnrBufferEndpoint.point event non_table_step.

Local Abbreviation anchored n K := (In (S n) (NativeUnrBufferStack.automatics K)).

Local Ltac body_at n args :=
  let decl := eval vm_compute in (kernel_function n) in
  let code := match decl with Some ?f => f end in
  let Decl := fresh "Decl" in
  let Entry := fresh "Entry" in
  assert (Decl : kernel_function n = Some code) by (vm_compute; reflexivity);
  pose proof (NativeUnrRunWithin.entered_function n code 0%N args Decl) as Entry;
  cbn [NativeUnrMarks.variant] in Entry;
  rewrite Entry; clear Entry Decl.

Local Ltac head_command :=
  lazymatch goal with |- paired ?c ?K ?s ?last ?F ?u =>
    let cmd := eval hnf in c in change (paired cmd K s last F u)
  end.

Local Ltac control_step :=
  refine (paired_step _ _ _ (Action Control) _ _ _ _ _ _ _ _ eq_refl _);
    [split; [reflexivity|intros; split; first [exact I|reflexivity]]
    |intros E pick; reflexivity|].

Definition source_arguments :=
  [EId "context_" []; EId "locals_" [];
   EIndex (EMember (EId "primitive" []) "arguments") (EInt 0 SufNone); EId "limits_" []].
Definition convert_tail id rest :=
  SSeq (SDecl (TyRef (TyConst (TyName "IntType" []))) "target"
          (IEq (EMember (EId "primitive" []) "type")))
    (SSeq (SDecl TyAuto "source" (IEq (ECall (EFunction id) source_arguments))) rest).
Definition conversion_method id rest :=
  Func "Builder::define_conversion" "kernel/src/linear.cpp" true "Builder" false false false []
    [Param (TyName "std::uint32_t" []) "variable";
     Param (TyRef (TyConst (TyName "Prim" []))) "primitive"] [None;None]
    (TyName "std::expected" [TyName "void" []; TyName "CoreError" []]) []
    (Some (scope_prefix (convert_tail id rest))).

Definition type_of_call := context_function "type_of" 0.
Lemma conversion_site : exists rest, kernel_function 448 = Some (conversion_method type_of_call rest).
Proof.
  let f := eval vm_compute in (kernel_function 448) in
  change (exists rest, f = Some (conversion_method type_of_call rest)).
  eexists. reflexivity.
Qed.

Definition conversion_parameters a addr p :=
  [("primitive",LRef (RClass C_Prim) p); ("variable",LObj (RInt (KU 32)) addr);
   ("this",LRef RAny (at_cell a))].
Definition bind_conversion a ix p id rest :=
  NativeUnrLibrary.into kernel_layout (RInt (KU 32)) (RVal (V_index ix))
    (fun v => Begin v (fun addr =>
      NativeUnrLibrary.bind_reference kernel_layout (RClass C_Prim) (RLoc p)
        (fun q => NativeUnrSource.body_in kernel_names kernel_global kernel_layout kernel_tables
           NativeUnrRun.kernel_marks division_scope division_kind (scope_prefix (convert_tail id rest))
           (conversion_parameters a addr q)) (fun v => Leave (Return v)))).
Lemma conversion_binds : forall a ix p id rest, kernel_function 448 = Some (conversion_method id rest) ->
  NativeUnrRun.kernel_enter 448 [RLoc (at_cell a);RVal (V_index ix);RLoc p] = bind_conversion a ix p id rest.
Proof.
  intros * Decl.
  pose proof (NativeUnrRunWithin.entered_function _ _ 0%N [RLoc (at_cell a);RVal (V_index ix);RLoc p] Decl)
    as Entry. cbn [NativeUnrMarks.variant] in Entry. rewrite Entry. reflexivity.
Qed.

Definition after_conversion n c :=
  Leave (quiet (close_scope (S n)) (fun _ =>
    Leave (then_ (done c) (done CNext) (fun u =>
      NativeUnrSource.returned division_kind u (fun v => Leave (Return v)))))).
Definition conversion_code a n p rest :=
  run_statement division_kind None
    (("frame",LObj (RClass 9%positive) (at_cell (S (S n)))) :: conversion_parameters a (at_cell n) p)
    (convert_tail type_of_call rest) (fun _ => done CNext) (after_conversion n).

Definition index_cell ix := Cell 0 (V_index ix).
Definition conversion_frame a N n ix r :=
  frame_at a ((n,index_cell ix) :: N) (S n) (has_level r).
Definition conversion_stack n k K := short_stack (S n) (Automatic n :: Caller k :: K).

Lemma indexed_level : forall M N a r n ix,
  a < n -> took_level a M r N ->
  took_level a ((n,index_cell ix) :: M) r ((n,index_cell ix) :: N).
Proof.
  intros * Low Store. destruct r; [now rewrite (Store : N = M)|].
  apply NativeCxxLogic.assign_there; [exact (Nat.lt_neq _ _ Low)|exact Store].
Qed.

Lemma opens_conversion_exact : forall a M n r N p k K ix w s x,
  a < n -> (Z.of_nat r < 4294967296)%Z -> fetch M (NativeCxxValue.member (at_cell a) F_fuel_) = Some (enc_fuel r) ->
  took_level a M r N -> root p < n ->
  fetch M p = Some (NativeKernelLinear.enc_prim Syntax.OConvert w s [x]) -> fits_index ix ->
  exists cmd rest,
    kernel_function 448 = Some (conversion_method type_of_call rest) /\
    paired (convert_entry a ix p k) K (State M n)
      cmd (conversion_stack n k K) (conversion_frame a N n ix r) /\
    match r with
    | 0 => exists fail, cmd = report_limit fail /\
        forall fields, let err := VObj C_CoreError fields in
        fail (RVal (VUnexpected err)) = after_conversion n (CReturn (RVal (VExp RUnit (RClass C_CoreError) false err)))
    | S _ => cmd = conversion_code a n p rest
    end.
Proof.
  intros * Low Bound Read Store Older Prim Fit.
  set (P := (n,index_cell ix) :: M).
  assert (Preserved : took_level a P r ((n,index_cell ix) :: N)).
  { exact (indexed_level _ _ _ _ _ _ Low Store). }
  assert (Fuel : fetch P (NativeCxxValue.member (at_cell a) F_fuel_) = Some (enc_fuel r)).
  { unfold P. now rewrite NativeCxxLogic.fetch_there by exact (Nat.lt_neq _ _ Low). }
  assert (Loaded : fetch P p = Some (NativeKernelLinear.enc_prim Syntax.OConvert w s [x])).
  { unfold P. now rewrite NativeCxxLogic.fetch_there by exact (Nat.lt_neq _ _ Older). }
  destruct conversion_site as (rest & Decl).
  eexists. exists rest. split; [exact Decl|]. split.
  unfold convert_entry. change convert_index_call with 448%positive.
  control_step. rewrite (conversion_binds _ _ _ _ _ Decl).
  head_command. rewrite (NativeKernelLinearMembers.convert_index _ Fit). apply paired_begin.
  head_command. eapply paired_peek; [exact Loaded|intros; discriminate|].
  head_command. eapply paired_peek; [exact Fuel|intros; discriminate|].
  head_command. refine (checked_scope a P (S n) r _ _ _ _ _ _ ltac:(lia) Bound Fuel Preserved _).
  head_command. apply paired_begin.
  control_step.
  head_command. eapply paired_load;
    [unfold fetch; cbn [born memory next root at_cell member lookup]; rewrite Nat.eqb_refl; reflexivity
    |reflexivity|intros; discriminate|].
  head_command. cbn [born memory next]. control_step.
  body_at 28%positive [RLoc (at_cell (S (S n)))]. control_step.
  head_command. eapply paired_load;
    [unfold fetch; cbn [born memory next root at_cell member lookup]; rewrite Nat.eqb_refl; reflexivity
    |reflexivity|intros; discriminate|].
  control_step. control_step.
  apply paired_rest.
  destruct r as [|r].
  - eexists. split. unfold report_limit.
    lazymatch goal with |- ?x = ?y => let c := eval hnf in x in change (c = y) end.
    f_equal. lazymatch goal with |- ?x = ?y => let c := eval hnf in x in change (c = y) end.
    reflexivity.
    intros. reflexivity.
  - reflexivity.
Qed.

Corollary opens_conversion : forall a M n r N p k K ix w s x,
  a < n -> (Z.of_nat r < 4294967296)%Z -> fetch M (NativeCxxValue.member (at_cell a) F_fuel_) = Some (enc_fuel r) ->
  took_level a M r N -> root p < n ->
  fetch M p = Some (NativeKernelLinear.enc_prim Syntax.OConvert w s [x]) -> fits_index ix ->
  exists cmd rest,
    kernel_function 448 = Some (conversion_method type_of_call rest) /\
    paired (convert_entry a ix p k) K (State M n)
      cmd (conversion_stack n k K) (conversion_frame a N n ix r) /\
    match r with
    | 0 => exists fail, cmd = report_limit fail
    | S _ => cmd = conversion_code a n p rest
    end.
Proof.
  intros * Low Bound Read Store Older Prim Fit.
  destruct (opens_conversion_exact a M n r N p k K ix w s x Low Bound Read Store Older Prim Fit)
    as (cmd & rest & Body & Run & Case).
  exists cmd,rest. split; [exact Body|]. split; [exact Run|]. destruct r; [|exact Case].
  destruct Case as (fail & Code & _). now exists fail.
Qed.

(* Every operand here only reads the same heap. Evaluate the live picks
   in their chosen order and gather those reads by formal parameter. *)
Section ObservedArguments.
Context {mode : path_mode} {D : Type} (asking : nat -> nat -> list need -> list D)
  (writing : bool -> place -> value -> list D).

Definition observing_argument E K s u r :=
  forall k, @NativeUnrTableClientPath.following mode D asking writing E [] (Running (act u k) K s) (Running (k r) K s).

Lemma arguments_observed_each : forall E K s rs p,
  Forall (fun x => observing_argument E K s (snd x) (NativeUnrOrder.table rs (fst x))) p ->
  forall A got (k : list (nat * rv) -> prog A) c,
    @NativeUnrTableClientPath.following mode D asking writing E [] (Running (each p got k c) K s)
      (Running (k (rev (NativeUnrOrder.noted rs p) ++ got) c) K s).
Proof.
  intros * Read. induction Read as [|[i u] p Head _ IH]; intros A got k c.
  - apply (seen_resting asking writing).
  - cbn [each NativeUnrOrder.noted map rev fst snd sequel] in Head |- *.
    rewrite <- app_assoc.
    refine (seen_passage_join asking writing E [] _ _ [] _ (Head _) _).
    exact (IH A _ k c).
Qed.

Lemma arguments_observed : forall E K s us rs digit,
  Forall2 (observing_argument E K s) us rs ->
  forall A (k : list rv -> prog A) c,
  @NativeUnrTableClientPath.following mode D asking writing E [] (Running (in_any_order digit us k c) K s) (Running (k rs c) K s).
Proof.
  intros * Read A k c.
  set (p := NativeCxxOperands.ordered (List.length us) digit (NativeCxxOperands.indexed 0 us)).
  assert (Perm : Permutation p (NativeCxxOperands.indexed 0 us)).
  { apply NativeCxxOrder.ordered_perm. apply NativeCxxOrder.indexed_length. }
  assert (Len : List.length us = List.length rs).
  { clear p Perm. induction Read; cbn; congruence. }
  assert (Each : Forall (fun x => observing_argument E K s (snd x)
    (NativeUnrOrder.table rs (fst x))) p).
  { apply Forall_forall. intros [i u] Here. cbn [fst snd].
    apply (Permutation_in _ Perm), NativeCxxOrder.indexed_in in Here as [_ Here].
    rewrite Nat.sub_0_r in Here.
    destruct (NativeUnrOrder.Forall2_at _ _ _ _ _ Read _ _ Here) as (r & At & Value).
    rewrite (NativeUnrOrder.table_at _ _ _ At). exact Value. }
  assert (Result : NativeCxxOperands.gathered (List.length us) 0 (rev (NativeUnrOrder.noted rs p)) = Some rs).
  { rewrite Len. apply NativeCxxOrder.gathered_found. intros i r At. cbn [Nat.add].
    apply NativeCxxOrder.found_in.
    - rewrite map_rev. apply NoDup_rev. unfold NativeUnrOrder.noted. rewrite map_map.
      eapply Permutation_NoDup; [apply Permutation_map; exact (Permutation_sym Perm)|].
      change (NoDup (map fst (NativeCxxOperands.indexed 0 us))).
      rewrite NativeCxxOrder.indexed_first. apply seq_NoDup.
    - assert (InRange : i < List.length us) by (rewrite Len; apply nth_error_Some; congruence).
      destruct (nth_error us i) as [u|] eqn:Lookup; [|apply nth_error_None in Lookup; lia].
      apply in_rev. rewrite rev_involutive. apply in_map_iff. exists (i,u). split.
      + cbn [fst]. now rewrite (NativeUnrOrder.table_at _ _ _ At).
      + apply (Permutation_in _ (Permutation_sym Perm)). apply NativeCxxOrder.indexed_in.
        split; [lia|now rewrite Nat.sub_0_r]. }
  unfold in_any_order. fold p.
  refine (seen_passage_join asking writing E [] _ _ [] _ (arguments_observed_each _ _ _ _ _ Each A [] _ _) _).
  rewrite app_nil_r,Result. apply (seen_resting asking writing).
Qed.
End ObservedArguments.

Definition reads_argument E K s u r :=
  forall k, passage E [] (Running (act u k) K s) (Running (k r) K s).

Lemma argument_reads : forall E K s rs p,
  Forall (fun x => reads_argument E K s (snd x) (NativeUnrOrder.table rs (fst x))) p ->
  forall A got (k : list (nat * rv) -> prog A) c,
    passage E [] (Running (each p got k c) K s)
      (Running (k (rev (NativeUnrOrder.noted rs p) ++ got) c) K s).
Proof. exact (arguments_observed_each (mode:=ClientOnly) (fun a j ns => [(a,j,ns)]) (fun _ _ _ => [])). Qed.

Lemma arguments_in_order : forall E K s us rs digit,
  Forall2 (reads_argument E K s) us rs ->
  forall A (k : list rv -> prog A) c,
  passage E [] (Running (in_any_order digit us k c) K s) (Running (k rs c) K s).
Proof. exact (arguments_observed (mode:=ClientOnly) (fun a j ns => [(a,j,ns)]) (fun _ _ _ => [])). Qed.

Lemma load_element : forall E K s p x k z,
  NativeCxxValue.path p <> [] ->
  fetch (memory s) p = Some (VVec (RClass C_Term) [x]) ->
  passage E [] (Running (k (VVec (RClass C_Term) [x])) K s) z ->
  passage E [] (Running (Load p k) K s) z.
Proof.
  intros * Member Read Run.
  refine (crossing _ _ (Action Access) _ _ _ _ _ Run).
  - split; [reflexivity|intros]. split; [exact I|].
    cbn [NativeUnrBufferHost.strayb]. unfold NativeUnrBufferHost.whole.
    destruct (NativeCxxValue.path p); [contradiction|apply andb_false_r].
  - intros. cbn [step NativeUnrMachine.perform]. now rewrite Read.
Qed.

Definition convert_inputs pc q i j operand pl :=
  [RLoc pc; RVal (VSpan q i j); RLoc operand; RLoc pl].

Local Ltac start_read :=
  lazymatch goal with |- passage ?E ?rs (Running ?cmd ?K ?s) ?z =>
    let cmd := eval hnf in cmd in change (passage E rs (Running cmd K s) z)
  end.

(* The reference arguments retain their locations. The span is read by
   value and the subscript keeps the generation of its containing term. *)
Definition source_box ok v := VExp (RClass C_Type) (RClass C_CoreError) ok v.
Definition source_env a n p q :=
  [("source",LObj (RExp (RClass C_Type) (RClass C_CoreError)) q);
   ("target",LRef (RClass C_IntType) (NativeCxxValue.member p F_type));
   ("frame",LObj (RClass 9%positive) (at_cell (S (S n))))] ++ conversion_parameters a (at_cell n) p.
Definition source_tail a n p rest q :=
  run_statement division_kind None (source_env a n p q) rest
    (fun _ => done CNext) (fun u => Leave (after_conversion n u)).
Definition source_callback a n p rest (k : rv -> command) :=
  forall ok v, k (RVal (source_box ok v)) = Begin (source_box ok v) (source_tail a n p rest).

Lemma source_reads_with : forall E K M c a n p rest w s x pc q i j pl cl,
  let ty := NativeCxxValue.member p F_type in
  let args := NativeCxxValue.member p F_arguments in
  let operand := extend (generation cl) args (PIdx 0) in
  fetch M (NativeCxxValue.member (at_cell a) F_context_) = Some (VRef pc) ->
  fetch M (NativeCxxValue.member (at_cell a) F_locals_) = Some (VSpan q i j) ->
  fetch M (NativeCxxValue.member (at_cell a) F_limits_) = Some (VRef pl) ->
  fetch M ty = Some (type_value w s) ->
  fetch M args = Some (VVec (RClass C_Term) [enc_of_term x]) ->
  lookup (root p) M = Some cl -> current p cl = true ->
  exists k, passage E [] (Running (conversion_code a n p rest) K (State M c))
    (Running (Invoke type_of_call (convert_inputs pc q i j operand pl) k) K (State M (S c))) /\
    source_callback a n p rest k.
Proof.
  intros * Ctx Locals Limits Ty Args AtCell Current.
  assert (Field : NativeCxxValue.path args <> []).
  { unfold args, NativeCxxValue.member. cbn [NativeCxxValue.path]. intros Empty. apply (f_equal (@List.length _)) in Empty.
    rewrite length_app in Empty. cbn [List.length] in Empty. lia. }
  eexists. split. { start_read. eapply pass_peek; [exact Ty|reflexivity|].
  cbn [type_value enc_int has_type]. start_read. apply pass_order; intro digit.
  cbv beta.
  lazymatch goal with |- passage _ _ (Running (@in_any_order ?A _ ?us ?f ?k) _ ?s) _ =>
    let head := eval hnf in us in
    let args := lazymatch head with ?x :: ?t1 =>
      let tail := eval hnf in t1 in
      lazymatch tail with ?y :: ?t2 =>
        let more := eval hnf in t2 in
        lazymatch more with ?z :: ?t3 =>
          let last := eval hnf in t3 in
          lazymatch last with ?j :: ?ts => constr:([x;y;z;j]) end end end end in
    change us with args;
    refine (passage_join E [] _ _ [] _
      (arguments_in_order E K s args (convert_inputs pc q i j operand pl) digit _ A f k) _)
  end.
  - constructor.
    + intro k. eapply pass_peek; [exact Ctx|reflexivity|apply resting].
    + constructor.
      * intro k. eapply pass_load; [exact Locals|reflexivity|reflexivity|apply resting].
      * constructor.
        -- intro k. remember NativeUnrRun.kernel_marks as marks eqn:Marks.
           assert (Vector : NativeUnrMarks.table_here marks division_scope
             (EMember (EId "primitive" []) "arguments") = false) by (subst; vm_compute; reflexivity).
           start_read. rewrite Vector.
           eapply load_element; [exact Field|exact Args|].
           eapply load_element; [exact Field|exact Args|].
           eapply pass_part; [exact AtCell|exact Current|apply resting].
        -- constructor; [|constructor].
           intro k. eapply pass_peek; [exact Limits|reflexivity|apply resting].
  - apply resting. }
  intros ok v. reflexivity.
Qed.

Lemma source_reads : forall E K M c a n p rest w s x pc q i j pl cl,
  let ty := NativeCxxValue.member p F_type in
  let args := NativeCxxValue.member p F_arguments in
  let operand := extend (generation cl) args (PIdx 0) in
  fetch M (NativeCxxValue.member (at_cell a) F_context_) = Some (VRef pc) ->
  fetch M (NativeCxxValue.member (at_cell a) F_locals_) = Some (VSpan q i j) ->
  fetch M (NativeCxxValue.member (at_cell a) F_limits_) = Some (VRef pl) ->
  fetch M ty = Some (type_value w s) ->
  fetch M args = Some (VVec (RClass C_Term) [enc_of_term x]) ->
  lookup (root p) M = Some cl -> current p cl = true ->
  exists k, passage E [] (Running (conversion_code a n p rest) K (State M c))
    (Running (Invoke type_of_call (convert_inputs pc q i j operand pl) k) K (State M (S c))).
Proof.
  intros * Ctx Locals Limits Ty Args AtCell Current.
  destruct (source_reads_with E K M c a n p rest w s x pc q i j pl cl Ctx Locals Limits Ty Args AtCell Current)
    as (k & Run & _). now exists k.
Qed.

Definition type_reply ds G x := expects (RClass C_Type) enc_ty
  (fun t => NativeKernelTrees.ty_fits t /\ Typing.type_of (signature_of ds) G x = Some t).

(* type_of is pure. Its report determines the unchanged heap, return or
   throw, and the clock on the suspended caller for every suffix policy. *)
Lemma type_response_client : forall i origin pre base sigma own h k K M n a ds limits G r St
    ctx locals operand limit x mark close,
  let args := [ctx; locals; operand; limit] in let c := Invoke type_of_call args k in
  let entry := (sigma,Running c K (State M n)) in
  through_call i origin (table_reply i base) pre entry ->
  client_at i (at_host i sigma own h c K) entry ->
  NativeKernelLinear.builder_at M a ds limits G r St ->
  NativeKernelInterface.context_at M ctx ds -> NativeKernelInterface.locals_at M locals G ->
  NativeCxxLogic.gives M operand (enc_of_term x) -> NativeKernelTrees.term_fits x ->
  NativeKernelInterface.limits_at M limit limits -> resumes i origin mark close -> anchored mark K ->
  forall policy, exists es tau f answer held,
    let target := (tau,ends k K (State M f) answer) in
    let final := response_point (actual i) tau own held k K answer 0 in
    let picks := combine_turns entry base policy in
    through_call i entry (table_reply i policy) es target /\
    through_call i origin (table_reply i picks) (pre ++ es) target /\
    client_at i final target /\ n <= f /\ close picks (pre ++ es) target /\
    (owed i -> fit (environment i) -> policy = turn (actual i) ->
       host_walk (at_host i sigma own h c K) es final) /\
    match answer with
    | Normal v => type_reply ds G x v
    | Thrown e => NativeCxxLogic.only_allocation e /\ caused (actual i) es e
    end.
Proof.
  intros * Before At Model Ctx Locals Given Fit Limits Finish Slot policy.
  destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Model) as [fields Obj].
  pose proof (NativeKernelLinearMembers.moved_refl _ _ _ _ _ _ _ Model) as Same.
  pose proof (running_below _ _ _ _ _ _ _ _ At) as Low.
  set (pi := table_reply i policy). set (E := replying (environment i) pi).
  pose proof (NativeKernelCheckRefinement.type_of_ok (NativeUnrRun.choosing_as E)
    _ _ _ _ ds G (native_of_term x) limits M n Low Ctx Locals Given
    (proj2 (NativeKernelTrees.term_fits_iff _) Fit) Limits) as Text.
  destruct Text as ([[N f] v|[N f] e| |] & (depth & Stop) & Post); try contradiction.
  - destruct Post as (Eq & Later & Good). change (N = M) in Eq. subst N.
    pose proof (evaluated_report E type_of_call args depth (State M n)
      (State M f) (Normal v) (Stop depth (le_n depth))) as Report.
    destruct (NativeUnrTableClientCalls.project_client i pi sigma own h type_of_call args k K M n _ a _ _ M f _
      At Obj Same Later ltac:(vm_compute; reflexivity) Report) as (es & tau & cl & _ & Run & Back & Moves).
    exists es,tau,f,(Normal v),(replaced a cl f h).
    pose proof (join_same _ _ _ _ _ _ _ _ Before Run ltac:(intros [Lost|Lost]; discriminate)) as Whole.
    split; [exact Run|]. split; [exact Whole|]. split; [exact Back|]. split; [exact Later|].
    split; [exact (Finish _ _ _ Whole Slot)|].
    split; [intros Ow Ready ->;exact (Moves Ow Ready eq_refl)|].
    destruct Good as [(t & -> & Valid & u & Eq & Typed)|Bad]; [|now right].
    rewrite term_of_encoded in Eq. injection Eq as <-.
    left. exists t. exact (conj eq_refl (conj Valid Typed)).
  - destruct Post as (Eq & Later & Raised). change (N = M) in Eq. subst N.
    pose proof (evaluated_report E type_of_call args depth (State M n)
      (State M f) (Thrown e) (Stop depth (le_n depth))) as Report.
    destruct (NativeUnrTableClientCalls.project_client i pi sigma own h type_of_call args k K M n _ a _ _ M f _
      At Obj Same Later ltac:(vm_compute; reflexivity) Report) as (es & tau & cl & Cost & Run & Back & Moves).
    exists es,tau,f,(Thrown e),(replaced a cl f h).
    pose proof (join_same _ _ _ _ _ _ _ _ Before Run ltac:(intros [Lost|Lost]; discriminate)) as Whole.
    split; [exact Run|]. split; [exact Whole|]. split; [exact Back|]. split; [exact Later|].
    split; [exact (Finish _ _ _ Whole Slot)|].
    split; [intros Ow Ready ->;exact (Moves Ow Ready eq_refl)|]. split; [exact Raised|].
    destruct (Cost e eq_refl Raised) as (clock & j & ns & In & Fault).
    exists clock,j,ns. exact (conj (asked_for _ _ _ _ In) Fault).
Qed.

Lemma type_response : forall i origin pre base sigma own h k K M n a ds limits G r St
    ctx locals operand limit x mark close,
  let args := [ctx; locals; operand; limit] in let c := Invoke type_of_call args k in
  let entry := (sigma,Running c K (State M n)) in
  through_call i origin (table_reply i base) pre entry ->
  client_at i (at_host i sigma own h c K) entry ->
  NativeKernelLinear.builder_at M a ds limits G r St ->
  NativeKernelInterface.context_at M ctx ds -> NativeKernelInterface.locals_at M locals G ->
  NativeCxxLogic.gives M operand (enc_of_term x) -> NativeKernelTrees.term_fits x ->
  NativeKernelInterface.limits_at M limit limits -> resumes i origin mark close -> anchored mark K ->
  forall policy, exists es tau f answer held,
    let target := (tau,ends k K (State M f) answer) in
    let final := response_point (actual i) tau own held k K answer 0 in
    let picks := combine_turns entry base policy in
    through_call i entry (table_reply i policy) es target /\
    through_call i origin (table_reply i picks) (pre ++ es) target /\
    client_at i final target /\ n <= f /\ close picks (pre ++ es) target /\
    match answer with
    | Normal v => type_reply ds G x v
    | Thrown e => NativeCxxLogic.only_allocation e /\ caused (actual i) es e
    end.
Proof.
  intros * Before At Model Ctx Locals Given Fit Limits Finish Slot policy.
  destruct (type_response_client i origin pre base sigma own h k K M n a ds limits G r St
    ctx locals operand limit x mark close Before At Model Ctx Locals Given Fit Limits Finish Slot policy)
    as (es & tau & f & answer & held & Local & Through & End & Time & Done & _ & Answer).
  exists es,tau,f,answer,held. split; [exact Local|]. split; [exact Through|].
  split; [exact End|]. split; [exact Time|]. exact (conj Done Answer).
Qed.

Definition selecting_type i origin pre base sigma own h K M n a p rest x r
    pending D m slot gen vt cq gq t dt g A B method j ds limits G (close : closing) :=
  let c := conversion_code a n p rest in
  let first := (at_host i sigma own h c K,pre) in
  exists k pc q addr pl enter es events held,
    let args := convert_inputs pc q addr (List.length G) enter pl in
    let cmd := Invoke type_of_call args k in
    let site := (sigma,Running cmd K (State M (S r))) in
    requests es = [] /\ requests events = [] /\
    host_walk (fst first) events (at_host i sigma own held cmd K) /\
    carrying i origin base (pre ++ es) sigma own held cmd K M (S r)
      a pending D m slot gen vt cq gq t dt g A B method j /\
    close base (pre ++ es) site /\ source_callback a n p rest k /\
    NativeKernelInterface.context_at M (RLoc pc) ds /\
    NativeKernelInterface.locals_at M (RVal (VSpan q addr (List.length G))) G /\
    fetch M enter = Some (enc_of_term x) /\ NativeKernelInterface.limits_at M (RLoc pl) limits /\
    forall policy, exists fs tau f answer last,
      let target := (tau,ends k K (State M f) answer) in
      let final := response_point (actual i) tau own last k K answer 0 in
      let picks := combine_turns site base policy in
      through_call i site (table_reply i policy) fs target /\
      through_call i origin (table_reply i picks) ((pre ++ es) ++ fs) target /\
      client_at i final target /\ S r <= f /\ close picks ((pre ++ es) ++ fs) target /\
      match answer with
      | Normal v => type_reply ds G x v
      | Thrown e => NativeCxxLogic.only_allocation e /\ caused (actual i) fs e
      end.

Lemma conversion_inputs : forall E K M r a n p rest w s x ds limits G budget St,
  NativeKernelLinear.builder_at M a ds limits G budget St ->
  fetch M p = Some (NativeKernelLinear.enc_prim Syntax.OConvert w s [x]) ->
  exists k pc q addr pl enter,
    let args := convert_inputs pc q addr (List.length G) enter pl in
    passage E [] (Running (conversion_code a n p rest) K (State M r))
      (Running (Invoke type_of_call args k) K (State M (S r))) /\
    source_callback a n p rest k /\
    NativeKernelInterface.context_at M (RLoc pc) ds /\
    NativeKernelInterface.locals_at M (RVal (VSpan q addr (List.length G))) G /\
    fetch M enter = Some (enc_of_term x) /\ NativeKernelInterface.limits_at M (RLoc pl) limits.
Proof.
  intros * Model Prim.
  pose proof Model as (stamp & b & pc & pl & lv & rev & q & addr & carrier & before & after &
    Builder & Form & _ & CT & Good & _ & Lim & Valid & Env & _ & Size & Sequence & Len & Types).
  destruct Form as (hints & names & vals & divs & ranges & _ & -> & _). subst lv.
  pose proof (NativeCxxHeapLogic.fetch_cell _ _ _ _ Builder) as Object.
  assert (Ctx : fetch M (NativeCxxValue.member (at_cell a) F_context_) = Some (VRef pc))
    by (eapply NativeCxxLogic.fetch_member; [exact Object|reflexivity]).
  assert (Loc : fetch M (NativeCxxValue.member (at_cell a) F_locals_) = Some (VSpan q addr (List.length G)))
    by (eapply NativeCxxLogic.fetch_member; [exact Object|reflexivity]).
  assert (Lmt : fetch M (NativeCxxValue.member (at_cell a) F_limits_) = Some (VRef pl))
    by (eapply NativeCxxLogic.fetch_member; [exact Object|reflexivity]).
  assert (Ty : fetch M (NativeCxxValue.member p F_type) = Some (type_value w s))
    by (eapply NativeCxxLogic.fetch_member; [exact Prim|reflexivity]).
  assert (Arg : fetch M (NativeCxxValue.member p F_arguments) = Some (VVec (RClass C_Term) [enc_of_term x]))
    by (eapply NativeCxxLogic.fetch_member; [exact Prim|reflexivity]).
  unfold fetch in Prim. destruct (lookup (root p) M) as [cl|] eqn:Found; [|discriminate].
  destruct (current p cl) eqn:Version; [|discriminate].
  destruct (source_reads_with E K M r a n p rest w s x pc q addr (List.length G) pl cl
    Ctx Loc Lmt Ty Arg Found Version) as (k & Text & Callback).
  set (enter := extend (generation cl) (NativeCxxValue.member p F_arguments) (PIdx 0)).
  assert (GivenCtx : NativeKernelInterface.context_at M (RLoc pc) ds)
    by (split; [exact Good|exists rev; exact CT]).
  assert (Locals : NativeKernelInterface.locals_at M (RVal (VSpan q addr (List.length G))) G).
  { split; [exact Len|]. split; [exact Types|]. right.
    exists q,addr,carrier,before,after. rewrite length_map, length_rev.
    exact (conj eq_refl (conj Size Sequence)). }
  assert (Operand : fetch M enter = Some (enc_of_term x)).
  { unfold enter. eapply NativeCxxLogic.fetch_extend; [exact Found|exact Arg|reflexivity]. }
  assert (Limits : NativeKernelInterface.limits_at M (RLoc pl) limits) by exact (conj Valid Lim).
  exists k,pc,q,addr,pl,enter.
  exact (conj Text (conj Callback (conj GivenCtx (conj Locals (conj Operand Limits))))).
Qed.

Lemma advance_to_type : forall i origin pre base sigma own h K M n a p rest w s x r
    pending D m slot gen vt cq gq t dt g A B method j ds limits G budget St mark close,
  let c := conversion_code a n p rest in
  carrying i origin base pre sigma own h c K M r
    a pending D m slot gen vt cq gq t dt g A B method j ->
  NativeKernelLinear.builder_at M a ds limits G budget St ->
  fetch M p = Some (NativeKernelLinear.enc_prim Syntax.OConvert w s [x]) ->
  NativeKernelTrees.term_fits x -> resumes i origin mark close -> anchored mark K ->
  selecting_type i origin pre base sigma own h K M n a p rest x r
    pending D m slot gen vt cq gq t dt g A B method j ds limits G close.
Proof.
  intros * (Through & At & Link & Count & Vars) Model Prim Fit Finish Slot.
  destruct (conversion_inputs (actual i) K M r a n p rest w s x ds limits G budget St Model Prim)
    as (k & pc & q & addr & pl & enter & Text & Callback & GivenCtx & Locals & Operand & Limits).
  set (args := convert_inputs pc q addr (List.length G) enter pl).
  set (call := Invoke type_of_call args k).
  destruct (client_progress i origin pre base sigma own h c K M r (fun _ => call) K
    (State M (S r)) (Normal (RVal VUnit)) [] Through At Text)
    as (es & events & held & Cost & Paid & Walk & Run & Seen).
  exists k,pc,q,addr,pl,enter,es,events,held.
  split; [exact Cost|]. split; [exact Paid|]. split; [exact Walk|]. split.
  { split; [exact Run|]. split; [exact Seen|]. split; [|exact (conj Count Vars)].
    pose proof (projected_view i sigma (fun _ => c) K own h M r (Normal (RVal VUnit)) At) as View.
    assert (Clean : NativeUnrBufferHost.tidy (actual i) own h)
      by (destruct At as ([_ Read] & _); inversion Read; assumption).
    pose proof (linked_view _ _ _ _ _ _ _ _ _ Link Clean View) as Map.
    exact (running_link _ _ _ _ _ _ _ _ _ _ _ _ _ _ Link Seen (map_clock _ _ _ _ _ (S r) Map)). }
  split; [exact (Finish _ _ _ Run Slot)|]. split; [exact Callback|]. split; [exact GivenCtx|].
  split; [exact Locals|]. split; [exact Operand|]. split; [exact Limits|].
  exact (type_response i origin (pre ++ es) base sigma own held k K M (S r) a ds limits G
    budget St (RLoc pc) (RVal (VSpan q addr (List.length G))) (RLoc enter) (RLoc pl)
    x mark close Run Seen Model GivenCtx Locals Operand Fit Limits Finish Slot).
Qed.

Definition entered_conversion i origin pre base sigma own h k K M n a ix p w s x fuel
    pending D m slot gen vt cq gq t dt g A B method j ds limits G St (close : closing) :=
  let initial := at_host i sigma own h (convert_entry a ix p k) K in
  exists N es saved cmd rest,
    let stack := conversion_stack n k K in
    let u := conversion_frame a N n ix fuel in
    let target := (sigma,Running cmd stack u) in
    kernel_function 448 = Some (conversion_method type_of_call rest) /\
    NativeKernelTrees.term_fits x /\ root p <> a /\ took_level a M fuel N /\ requests es = [] /\
    host_walk initial es (at_host i sigma own saved cmd stack) /\
    carrying i origin base (pre ++ es) sigma own saved cmd stack (memory u) (next u)
      a pending D m slot gen vt cq gq t dt g A B method j /\
    NativeKernelLinear.builder_at (memory u) a ds limits G (Nat.pred fuel) St /\
    fetch (memory u) p = Some (NativeKernelLinear.enc_prim Syntax.OConvert w s [x]) /\
    fetch (memory u) (at_cell n) = Some (V_index ix) /\ close base (pre ++ es) target /\
    match fuel with
    | 0 => exists fail, cmd = report_limit fail /\ at_limit i origin (initial,pre) own close
    | S _ => cmd = conversion_code a n p rest /\
        selecting_type i origin (pre ++ es) base sigma own saved stack (memory u) n a p rest x (next u)
          pending D m slot gen vt cq gq t dt g A B method j ds limits G close
    end.

(* Bind the by-value index before charging the scope. A failed scope
   reaches the diagnostic, otherwise the live input goes to type_of. *)
Lemma conversion_scope : forall i origin pre base sigma own h k K M n a ix p w s x fuel
    pending D m slot gen vt cq gq t dt g A B method j ds limits G St mark close,
  let c := convert_entry a ix p k in
  carrying i origin base pre sigma own h c K M n
    a pending D m slot gen vt cq gq t dt g A B method j ->
  NativeKernelLinear.builder_at M a ds limits G fuel St ->
  fetch M p = Some (NativeKernelLinear.enc_prim Syntax.OConvert w s [x]) -> root p <> a ->
  fits_index ix -> NativeKernelTrees.term_fits x -> resumes i origin mark close -> anchored mark K ->
  entered_conversion i origin pre base sigma own h k K M n a ix p w s x fuel
    pending D m slot gen vt cq gq t dt g A B method j ds limits G St close.
Proof.
  intros * (Through & At & Link & Count & Table & Low & Vars) Model Prim Apart Fit Good Finish Slot.
  destruct (NativeKernelLinearRanges.builder_fuel _ _ _ _ _ _ _ Model) as (Read & _ & Budget).
  assert (Small : (Z.of_nat fuel < 4294967296)%Z) by (unfold fuel_bound in Budget; lia).
  pose proof (running_below _ _ _ _ _ _ _ _ At) as Below.
  assert (Earlier : a < n) by exact (NativeCxxLogic.fetch_root _ _ _ _ Read Below).
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Prim Below) as Older.
  assert (Charge : exists N, took_level a M fuel N).
  { destruct fuel as [|r]; [exists M; reflexivity|].
    eapply NativeKernelLinearRanges.assign_fetched with (v := V_index (S r)).
    - repeat constructor.
    - eapply NativeCxxLogic.fetch_member; [exact Read|reflexivity]. }
  destruct Charge as [N Put].
  destruct (opens_conversion a M n fuel N p k K ix w s x Earlier Small Read Put Older Prim Fit)
    as (cmd & rest & Decl & Paired & Branch).
  destruct (Paired i sigma own h At) as (es & saved & Quiet & Walk & Steps & End).
  pose proof (projected_view i sigma (fun _ => c) K own h M n (Normal (RVal VUnit)) At) as View.
  assert (Tidy : NativeUnrBufferHost.tidy (actual i) own h)
    by (destruct At as ([_ Seen] & _); inversion Seen; assumption).
  pose proof (linked_view _ _ _ _ _ _ _ _ _ Link Tidy View) as Map.
  pose proof (indexed_level _ _ _ _ _ ix Earlier Put) as Step.
  destruct (level_frame _ _ a _ t _ (S n) pending ltac:(lia) Step
    (fresh_map T_divisions (rows t) g M n (divisions_field a) n (index_cell ix) (S n)
      (Nat.lt_neq _ _ Earlier) Map)
    (registered_fresh _ _ _ _ _ (index_cell ix) Earlier Count)) as (Kept & Fresh).
  set (u := conversion_frame a N n ix fuel).
  set (stack := conversion_stack n k K).
  assert (Reach : through_call i origin (table_reply i base) (pre ++ es)
    (sigma,Running cmd stack u)).
  { apply keep_course; [|intros [Lost|Lost]; discriminate].
    eapply course_app; [exact (proj1 Through)|exact (Steps _)]. }
  assert (Mark : anchored mark stack) by exact (or_intror (or_intror Slot)).
  exists N,es,saved,cmd,rest.
  split; [exact Decl|]. split; [exact Good|]. split; [exact Apart|].
  split; [exact Put|]. split; [exact Quiet|]. split; [exact Walk|].
  assert (Carried : carrying i origin base (pre ++ es) sigma own saved cmd stack (memory u) (next u)
    a pending D m slot gen vt cq gq t dt g A B method j).
  { split; [exact Reach|]. split; [exact End|].
    split; [exact (running_link _ _ _ _ _ _ _ _ _ _ _ _ (memory u) (next u) Link End Kept)|].
    split; [exact Fresh|]. split; [exact Table|]. split; [exact Low|].
    unfold u, conversion_frame, frame_at. cbn [born memory next].
    rewrite !NativeCxxLogic.fetch_there by (change (root (vars a)) with a; lia).
    destruct fuel as [|r]; [now rewrite (Put : N = M)|].
    now rewrite (variable_sibling a (NativeKernelLinearRanges.fuel_place a) _ _ _ _ eq_refl eq_refl Put). }
  split; [exact Carried|].
  assert (FreshModel : NativeKernelLinear.builder_at (memory u) a ds limits G (Nat.pred fuel) St).
  { exact (builder_scope _ _ _ _ _ fuel St (S n) _
      (builder_above _ _ _ _ _ _ _ n (index_cell ix) Model Earlier) ltac:(lia) Step). }
  split; [exact FreshModel|].
  assert (FreshPrim : fetch (memory u) p = Some (NativeKernelLinear.enc_prim Syntax.OConvert w s [x])).
  { unfold u, conversion_frame, frame_at. cbn [born memory next].
    rewrite !NativeCxxLogic.fetch_there by lia.
    destruct fuel as [|r]; [now rewrite (Put : N = M)|].
    unfold fetch. now rewrite (NativeUnrBufferEvidence.assign_spares _ _ _ _ _ _ Put Apart). }
  split; [exact FreshPrim|]. split.
  { unfold conversion_frame, frame_at. cbn [born memory next].
    rewrite NativeCxxLogic.fetch_there by (change (n <> S (S n)); lia).
    apply NativeCxxLogic.fetch_here. }
  split; [exact (Finish _ _ _ Reach Mark)|].
  destruct fuel as [|r].
  2: { split; [exact Branch|]. rewrite Branch in Carried.
       eapply advance_to_type; [exact Carried|exact FreshModel|exact FreshPrim|exact Good|exact Finish|exact Mark]. }
  destruct Branch as [fail ->]. exists fail. split; [reflexivity|].
  eapply limit_path; [exact (extend_client _ _ _ _ _ (follow_here _ pre) Walk)|exact Reach|
    exact End|exact Finish|exact Mark].
Qed.
