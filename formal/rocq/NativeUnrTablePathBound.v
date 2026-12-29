(* Carry both physical tables and the source continuation through the
   singleton and bound for every product accepted by variable. *)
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
  NativeCxxOrderBridge NativeKernelCheckRefinement Normalize.
From CppL Require Import NativeUnrTablePathBorrow NativeUnrTablePathCoverage NativeUnrTablePathState.
From CppL Require Import NativeUnrTablePathProduct NativeUnrTableRegistrationReads NativeUnrTableRegistrationRange.
From CppL Require NativeUnrTablePathValue NativeKernelLinearVariable NativeKernelLinearLevels NativeKernelLinearSteps
  NativeKernelLinearValueModel NativeKernelLinearConversion.
From CppL Require Import NativeUnrTablePathConversion NativeUnrTableRangeSteps NativeUnrTablePathSingleton
  NativeUnrTablePathRank NativeUnrTablePathOutcome NativeUnrTablePathReturn.
From CppL Require Export NativeUnrTablePathGuard.
From CppL Require NativeUnrTablePathConvertScope.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation source i pi := (course drawing reply event count (stepping i) pi).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Abbreviation host_walk := (walk NativeUnrBufferEndpoint.point event non_table_step).

Local Abbreviation active n ix M :=
  (State ((n%nat,Cell 1 (enc_expression [(ix,1%Z)] 0)) :: M) (S (S (S n%nat)))).
Local Abbreviation row_need T := ([Row (i_key T) (i_value T)]).
Local Abbreviation shown i sigma own h cmd K s :=
  (client_at i (at_host i sigma own h cmd K) (sigma,Running cmd K s)).

Inductive nested :=
| Direct
| Convert (x : Syntax.term)
| Divide (op : Syntax.op) (x y : Syntax.term).

Definition branch w s fs :=
  match fs with
  | [t] => match t with
  | Syntax.Prim op w' s' args =>
      if Nat.eqb w' w && Bool.eqb s' s then
        match args with
        | [x] => match op with Syntax.OConvert => Convert x | _ => Direct end
        | [x;y] => if Linear.is_division op then Divide op x y else Direct
        | _ => Direct
        end
      else Direct
  | _ => Direct end
  | _ => Direct
  end.

Lemma selected_operands : forall w s fs,
  match branch w s fs with
  | Direct => True
  | Convert x => fs = [Syntax.Prim Syntax.OConvert w s [x]]
  | Divide op x y =>
    fs = [Syntax.Prim op w s [x;y]] /\ (op = Syntax.OQuot \/ op = Syntax.ORem)
  end.
Proof.
  intros w s [|t [|t' fs]]; [exact I| |exact I].
  destruct t as [| | |op w' s' args| | | |]; try exact I.
  unfold branch. destruct (Nat.eqb w' w && Bool.eqb s' s) eqn:Test; [|exact I].
  apply andb_true_iff in Test. destruct Test as [W S].
  apply Nat.eqb_eq in W. apply (proj1 (Bool.eqb_true_iff s' s)) in S. subst w' s'.
  destruct args as [|x [|y [|z fs]]]; try exact I.
  - destruct op; exact I || reflexivity.
  - destruct op; try exact I; split; [reflexivity|auto|reflexivity|auto].
Qed.

Definition conversion_returned i origin pre base sigma own h H d K a b c ix w s x fuel
    cq A B method j gq tree dt pending D m slot gen vt ds limits G St first past (close : closing) :=
  exists cl k es events saved g,
    let p := prim_at (at_cell b) (generation cl) in
    let N := (d,Cell 0 (VPtr (Some p))) :: H in
    let n := S (conversion_clock d) in let L := Automatic d :: K in
    let call := convert_entry a ix p k in
    lookup b H = Some cl /\ requests es = [] /\ requests events = [] /\
    host_walk (at_host i sigma own h c K) events (at_host i sigma own saved call L) /\
    carrying i origin base (pre ++ es) sigma own saved call L N n
       a (S pending) D m slot gen vt cq gq tree dt g A B method j /\
    fetch N p = Some (NativeKernelLinear.enc_prim Syntax.OConvert w s [x]) /\
    fetch N (NativeCxxValue.member (at_cell a) F_fuel_) = Some (enc_fuel fuel) /\
    followed first (past ++ es) (at_host i sigma own saved call L) /\
    NativeKernelLinear.builder_at N a ds limits G fuel St /\
    NativeUnrTablePathConvertScope.entered_conversion i origin (pre ++ es) base sigma own saved
      k L N n a ix p w s x fuel (S pending) D m slot gen vt cq gq tree dt g A B method j ds limits G St close /\
    unit_response i origin (pre ++ es) base sigma own saved N n a convert_index_call
      [RVal (V_index ix);RLoc p] k L ds limits G fuel (conversion_post ds limits G St ix w s x) close.

Definition division_returned i origin pre base sigma own h H d K a b c
    op w s x y fuel cq A B method j gq tree dt pending D m slot gen vt ds limits G St first past (close : closing) :=
  let v := enc_of_term (Syntax.Prim op w s [x;y]) in
  let area := Site (divisions_field a) cq A B method j in
  exists cl k es saved now,
    let p := prim_at (at_cell b) (generation cl) in
    let N := (d,Cell 0 (VPtr (Some p))) :: H in
    let n := selector_clock d op in let L := Automatic d :: K in
    let call := division_entry a p k in let entry := (sigma,Running call L (State N n)) in
    lookup b H = Some cl /\ requests es = [] /\
    host_walk (at_host i sigma own h c K) es (at_host i sigma own saved call L) /\
    through_call i origin (table_reply i base) (pre ++ es) entry /\
    client_at i (at_host i sigma own saved call L) entry /\
    linked area saved gq tree dt now /\ retained a tree pending b v N /\
    division_use i origin (pre ++ es) base sigma own saved N n L a p k fuel w s x y
       cq A B method j gq tree dt now pending /\
    followed first (past ++ es) (at_host i sigma own saved call L) /\
    NativeKernelLinear.builder_at N a ds limits G fuel St /\
    Syntax.int_ty_ok w s = true /\ NativeKernelLinearValues.key_fits (quotient_key w s x y) /\
    guard_progress i origin (at_host i sigma own saved call L,pre ++ es) own close k L a p n fuel
      w s x y cq gq tree pending D m slot gen vt (division_model ds limits G St a w s x y) /\
    unit_response i origin (pre ++ es) base sigma own saved N n a 449
      [RLoc p] k L ds limits G fuel (division_post ds limits G St w s x y) close.

Definition selected_call i origin pre base sigma own h H d K a b c factors
    ix w s fs fuel cq A B method j gq tree dt pending D m slot gen vt ds limits G St first past (close : closing) :=
  match branch w s fs with
  | Direct =>
      exists g, carrying i origin base pre sigma own h c K H d
        a (S pending) D m slot gen vt cq gq tree dt g A B method j /\
        fetch H factors = Some (factor_vector fs) /\
        fetch H (NativeCxxValue.member (at_cell a) F_fuel_) = Some (enc_fuel fuel) /\
        close base pre (sigma,Running c K (State H d))
  | Convert x => conversion_returned i origin pre base sigma own h H d K a b c ix w s x fuel
      cq A B method j gq tree dt pending D m slot gen vt ds limits G St first past close
  | Divide op x y => NativeUnrBufferHost.whole own factors = false /\
      division_returned i origin pre base sigma own h H d K a b c
      op w s x y fuel cq A B method j gq tree dt pending D m slot gen vt ds limits G St first past close
  end.

(* Both nested calls use the live pointer to the same registered term.
   The division proof reaches the actual consultation of divisions_. *)
Lemma select_definition_read : forall i origin pre base sigma own h H d K a b index key frame t ty factors single
    kind cur test ok bad result yes no cont ret ix w s fs fuel fields
    cq A B method j gq tree dt pending D m slot gen vt old g ds limits G St first past stamp close,
  let c := select_code a index key frame t ty factors (at_cell b) single kind cur
    (conversion_branch test ok bad) result yes no cont ret in
  let area := Site (divisions_field a) cq A B method j in
  source i (table_reply i base) origin pre (sigma,Running c K (State H d)) ->
  shown i sigma own h c K (State H d) ->
  retained a tree pending b (enc_of_term (Normalize.rfactors w s fs)) H ->
  linked area old gq tree dt g -> variable_link a H D m slot gen vt ->
  fetch H factors = Some (factor_vector fs) -> NativeUnrBufferHost.whole own factors = false ->
  fetch H ty = Some (type_value w s) -> fetch H index = Some (V_index ix) -> fits_index ix ->
  fetch H (at_cell a) = Some (VObj C_Builder fields) ->
  fetch H (NativeCxxValue.member (at_cell a) F_fuel_) = Some (enc_fuel fuel) -> (Z.of_nat fuel < 4294967296)%Z ->
  Syntax.int_ty_ok w s = true -> NativeKernelTrees.term_fits (Normalize.rfactors w s fs) ->
  NativeKernelLinear.builder_at H a ds limits G fuel St -> ix < List.length (Linear.svars St) ->
  followed first past (at_host i sigma own h c K) ->
  resumes i origin stamp close -> In (S stamp) (NativeUnrBufferStack.automatics K) ->
  selected_call i origin pre base sigma own h H d K a b c factors
    ix w s fs fuel cq A B method j gq tree dt pending D m slot gen vt ds limits G St first past close.
Proof.
  intros * Before Client Keep Link Vars Factors Proper Ty Index Fit Builder Fuel Small OK Fits Model Length Prior Finish Slot.
  pose proof (running_below _ _ _ _ _ _ _ _ Client) as Below.
  pose proof (selected_operands w s fs) as Inputs.
  unfold selected_call. destruct (branch _ _ _) as [|x|op x y].
  - destruct (retained_link i area old gq tree dt g sigma own h c K H d a pending b _ eq_refl
      Link Keep Client) as (now & Here).
    pose proof (keep_course _ _ _ _ _ Before ltac:(intros [Lost|Lost]; discriminate)) as Run.
    exists now. split; [|exact (conj Factors (conj Fuel (Finish _ _ _ Run Slot)))].
    split; [exact Run|].
    exact (conj Client (conj Here (conj (proj1 Keep) Vars))).
  - subst fs. cbn [Normalize.rfactors Normalize.rmul NativeKernelTrees.term_fits] in Fits.
    destruct Fits as (_ & _ & X & _).
    destruct (activate_conversion_read i origin pre base sigma own h H d K a b index key frame t ty factors single
      kind cur test ok bad result yes no cont ret ix w s x fuel _ fields
      cq A B method j gq tree dt pending D m slot gen vt old g Before Client Keep Link Vars Factors Proper
      Ty Index Fit Builder Fuel) as (cl & k & es & events & saved & now & Look & Quiet & Free & Walk & Site & Prim & Read).
    destruct (pointed_builder H d a b cl ds limits G fuel St Syntax.OConvert w s [x]
      Below Model (proj1 (proj2 Keep)) Look) as (New & Apart & _).
    exists cl,k,es,events,saved,now. split; [exact Look|]. split; [exact Quiet|].
    split; [exact Free|]. split; [exact Walk|]. split; [exact Site|]. split; [exact Prim|]. split; [exact Read|].
    split.
    { eapply follow_part; [exact Prior|exact (physical_client _ _ _ Walk)|now rewrite Quiet,Free]. }
    split; [exact New|].
    split.
    { eapply NativeUnrTablePathConvertScope.conversion_scope; [exact Site|exact New|exact Prim|
        exact Apart|exact Fit|exact X|exact Finish|exact (or_intror Slot)]. }
    eapply conversion_response; [exact (proj1 Site)|exact (proj1 (proj2 Site))|exact New|
      exact Prim|exact Apart|exact Fit|exact Length|exact OK|exact X|exact Finish|exact (or_intror Slot)].
  - destruct Inputs as [-> Ops].
    pose proof Proper as Inside.
    split; [exact Inside|].
    cbn [Normalize.rfactors Normalize.rmul NativeKernelTrees.term_fits] in Fits.
    destruct Fits as (_ & _ & X & Y & _).
    destruct (activate_division i origin pre base sigma own h H d K a b index key frame t ty factors single
      kind cur (conversion_branch test ok bad) result yes no cont ret op w s x y fuel _ fields
      cq A B method j gq tree dt pending old g Before Client Keep Link Factors Ty Builder Fuel Small OK X Y Ops)
      as (cl & k & es & saved & now & Look & Free & Walk & _ & Run & Site & Here & Live & Use).
    unfold physical in Walk. rewrite Inside in Walk.
    destruct (pointed_builder H d a b cl ds limits G fuel St op w s [x;y]
      Below Model (proj1 (proj2 Keep)) Look) as (New & Apart & Prim).
    exists cl,k,es,saved,now. split; [exact Look|]. split; [exact Free|].
    split; [exact Walk|]. split; [exact Run|]. split; [exact Site|]. split; [exact Here|].
    split; [exact Live|]. split; [exact Use|]. split; [exact (follow_client _ _ _ _ _ Prior Walk)|].
    split; [exact New|].
    split; [exact OK|]. split; [exact (quotient_fits _ _ _ _ OK X Y)|].
    split.
    { pose proof (NativeCxxLogic.fetch_root _ _ _ _ Builder Below) as Earlier.
      pose proof (running_below _ _ _ _ _ _ _ _ Site) as Now.
      destruct Vars as (Table & Low & Load).
      eapply guard_model; [exact New|exact (quotient_fits _ _ _ _ OK X Y)|].
      refine (guard_walk i origin close _ base sigma own saved _ _ _ a _ k fuel w s x y
        cq A B method j gq tree dt now pending D m slot gen vt fields stamp
        _ _ _ _ _ _ _ _ Use Finish (or_intror Slot)).
      - split; [exact Table|]. split; [exact Low|].
        rewrite NativeCxxLogic.fetch_there; [exact Load|exact (Nat.lt_neq _ _ Earlier)].
      - destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ New) as [fields' Read].
        exact (NativeCxxLogic.fetch_root _ _ _ _ Read Now).
      - rewrite NativeCxxLogic.fetch_there; [exact Builder|exact (Nat.lt_neq _ _ Earlier)].
      - exact (proj1 (primitive_parts _ _ _ _ _ _ _ Prim)).
      - exact Apart.
      - exact (NativeCxxLogic.fetch_root _ _ _ _ Prim Now).
      - rewrite NativeCxxLogic.fetch_there; [exact Fuel|exact (Nat.lt_neq _ _ Earlier)].
      - exact Small. }
    eapply division_response; [exact Run|exact Site|exact New|exact Prim|exact Apart|exact Ops|exact OK|exact X|exact Y|
      exact Finish|exact (or_intror Slot)].
Qed.

Lemma select_definition : forall i origin pre base sigma own h H d K a b index key frame t ty factors single
    kind cur test ok bad result yes no cont ret ix w s fs fuel fields
    cq A B method j gq tree dt pending D m slot gen vt old g ds limits G St first past stamp close,
  let c := select_code a index key frame t ty factors (at_cell b) single kind cur
    (conversion_branch test ok bad) result yes no cont ret in
  let area := Site (divisions_field a) cq A B method j in
  source i (table_reply i base) origin pre (sigma,Running c K (State H d)) ->
  shown i sigma own h c K (State H d) ->
  retained a tree pending b (enc_of_term (Normalize.rfactors w s fs)) H ->
  linked area old gq tree dt g -> variable_link a H D m slot gen vt ->
  fetch H factors = Some (factor_vector fs) -> NativeCxxValue.path factors <> [] ->
  fetch H ty = Some (type_value w s) -> fetch H index = Some (V_index ix) -> fits_index ix ->
  fetch H (at_cell a) = Some (VObj C_Builder fields) ->
  fetch H (NativeCxxValue.member (at_cell a) F_fuel_) = Some (enc_fuel fuel) -> (Z.of_nat fuel < 4294967296)%Z ->
  Syntax.int_ty_ok w s = true -> NativeKernelTrees.term_fits (Normalize.rfactors w s fs) ->
  NativeKernelLinear.builder_at H a ds limits G fuel St -> ix < List.length (Linear.svars St) ->
  followed first past (at_host i sigma own h c K) ->
  resumes i origin stamp close -> In (S stamp) (NativeUnrBufferStack.automatics K) ->
  selected_call i origin pre base sigma own h H d K a b c factors
    ix w s fs fuel cq A B method j gq tree dt pending D m slot gen vt ds limits G St first past close.
Proof.
  intros * H0 H1 H2 H3 H4 H5 Path.
  exact (select_definition_read i origin pre base sigma own h H d K a b index key frame t ty
    factors single kind cur test ok bad result yes no cont ret ix w s fs fuel fields cq A
    B method j gq tree dt pending D m slot gen vt old g ds limits G St first past stamp
    close H0 H1 H2 H3 H4 H5 (factor_field own factors Path)).
Qed.

Definition bound_transition i origin pre base first past sigma own held M f ix a b h K index key frame t ty factors
    kind cur test ok bad result yes no rest cont ret w s parts fuel cq A B method j gq tree dt pending D m slot root_id vt
    ds limits G St (close : closing) :=
  let v := enc_of_term (Normalize.rfactors w s parts) in
  let conversion := conversion_branch test ok bad in
  let pi := table_reply i base in
  let tail := SSeq (division_selection conversion result yes no) rest in
  let run := with_bound a index key frame t ty factors kind cur tail cont ret (at_cell b) f in
  let selected := select_code a index key frame t ty factors (at_cell b) (at_cell f) kind cur
    conversion result yes no (fun env => run_statement kind cur env rest cont) (fun u => Leave (Leave (ret u))) in
  exists k es entry ns tau H d r cl,
    let code := bound_code a ty f k in
    let invoke := at_host i sigma own entry code K in
    let called := (sigma,Running code K (active f ix M)) in
    let after := replaced a cl d entry in
    let returned := response_point (actual i) tau own after k K r 0 in
    let target := (tau, ends k K (State H d) r) in
    let trace := (pre ++ es) ++ ns in
    requests es = [] /\ host_walk (at_host i sigma own held run K) es invoke /\
    through_call i origin pi (pre ++ es) called /\ client_at i invoke called /\
    completed a h (memory (active f ix M)) (S (S (S f))) (State H d) /\
    retained a tree pending b v H /\ variable_link a H D m slot root_id vt /\ through_call i called pi ns target /\
    through_call i origin pi trace target /\ client_at i returned target /\
    client_return i sigma own entry 455 [RLoc (at_cell a);RLoc (at_cell f);RLoc ty] k K ns tau after r /\
    bound_requests (actual i) f w ix (requests ns) r /\
    (match w with
     | 0 => requests ns = [] /\ State H d = active f ix M /\ r = Normal (accepted VUnit)
     | S _ => nested_terms i base sigma entry M f K a k ty ix ns target
     end) /\
    followed first ((past ++ es) ++ ns) returned /\
    close base trace target /\
    bound_post a ds limits G fuel (indexed_state St w s (Normalize.rfactors w s parts)) ix w s H r /\
    match r with
    | Thrown e => NativeCxxLogic.only_allocation e /\ caused (actual i) ns e
    | Normal value => exists fs saved, requests fs = [] /\
        ((value = accepted VUnit /\
          let final := at_host i tau own saved selected K in
          let z := (tau,Running selected K (State H (S d))) in
          host_walk returned fs final /\ followed first (((past ++ es) ++ ns) ++ fs) final /\
          through_call i origin pi (trace ++ fs) z /\
          client_at i final z /\
          let U := NativeKernelLinearVariable.variable_registered St w s (Normalize.rfactors w s parts) in
          NativeKernelLinear.builder_at H a ds limits G fuel U /\
          ix < List.length (Linear.svars U) /\
          selected_call i origin (trace ++ fs) base tau own saved H (S d) K
            a b selected factors ix w s parts fuel cq A B method j gq tree dt pending D m slot root_id vt
            ds limits G U first (((past ++ es) ++ ns) ++ fs) close) \/
         (exists err, value = rejected err /\ core_error err /\
          let failure := handle_error a index key frame t ty factors kind cur tail cont ret b f d in
          let u := born (VExp RUnit (RClass C_CoreError) false err) (State H d) in
          let final := at_host i tau own saved failure (Automatic d :: K) in
          let z := (tau,Running failure (Automatic d :: K) u) in
          retained a tree pending b v (memory u) /\
          host_walk returned fs final /\ followed first (((past ++ es) ++ ns) ++ fs) final /\
          through_call i origin pi (trace ++ fs) z /\
          client_at i final z))
    end.

Lemma advance_bound_read : forall i origin pre base first past sigma own held M f ix a b h g cs K index key frame t ty factors
    kind cur test ok bad result yes no rest cont ret w s parts fuel
    cq A B method j gq tree dt pending D m slot root_id vt old gen ds limits G St stamp close,
  let v := enc_of_term (Normalize.rfactors w s parts) in
  let conversion := conversion_branch test ok bad in
  let pi := table_reply i base in
  let tail := SSeq (division_selection conversion result yes no) rest in
  let run := with_bound a index key frame t ty factors kind cur tail cont ret (at_cell b) f in
  let area := Site (divisions_field a) cq A B method j in
  followed first past (at_host i sigma own held run K) ->
  source i pi origin pre (sigma,Running run K (active f ix M)) ->
  shown i sigma own held run K (active f ix M) ->
  retained a tree pending b v M -> linked area old gq tree dt gen ->
  NativeCxxLogic.below f M -> lookup a M = Some (Cell g (around h cs)) ->
  fetch M ty = Some (type_value w s) -> root ty <> a -> fits_index ix ->
  fetch M factors = Some (factor_vector parts) -> root factors <> a -> NativeUnrBufferHost.whole own factors = false ->
  fetch M index = Some (V_index ix) -> root index <> a -> variable_link a M D m slot root_id vt ->
  fetch M (NativeCxxValue.member (at_cell a) F_fuel_) = Some (enc_fuel fuel) -> (Z.of_nat fuel < 4294967296)%Z ->
  Syntax.int_ty_ok w s = true -> NativeKernelTrees.term_fits (Normalize.rfactors w s parts) ->
  NativeKernelLinear.builder_at M a ds limits G fuel (indexed_state St w s (Normalize.rfactors w s parts)) ->
  ix = List.length (Linear.svars St) ->
  resumes i origin stamp close -> In (S stamp) (NativeUnrBufferStack.automatics K) ->
  bound_transition i origin pre base first past sigma own held M f ix a b h K index key frame t ty factors
    kind cur test ok bad result yes no rest cont ret w s parts fuel cq A B method j gq tree dt pending D m slot root_id vt ds limits G St close.
Proof.
  intros * Prior Before Client Keep Link Low Old Ty Apart Fit Factors Other Proper Index Neq (Table & Bound & Vars) Fuel Small OK Fits Model Length Finish Slot.
  pose proof (NativeCxxHeapLogic.lookup_cons_ne a f (Cell 1 (enc_expression [(ix,1%Z)] 0)) M
    (Nat.lt_neq _ _ (Low _ _ Old))) as Lookup. rewrite Old in Lookup.
  pose proof (NativeCxxHeapLogic.fetch_cell _ _ _ _ Lookup) as Builder.
  destruct (paired_bound a index key frame t ty factors kind cur conversion result yes no rest
    cont ret b f K (active f ix M) _ Builder) as (k & Start & Yes & No).
  destruct (Start i sigma own held Client) as (es & entry & Free & Walk & Path & Seen).
  pose proof (course_app _ _ _ _ _ _ _ _ _ _ _ Before (Path pi)) as Invoke.
  destruct (bound_terms_report i base sigma own entry M f K a h cs g k ty w s ix
    Low Old Ty Apart OK Fit Seen) as (ns & tau & [H d] & r & cl & End & Result & Body & Back & Walk455 & Schedule & Nested).
  pose proof (bound_outcome i base sigma entry M f K a k ty ix w s ns tau (State H d) r
    ds limits G fuel _ Low Model Ty Apart OK Fit Nested) as Post.
  assert (Terms : match w with
    | 0 => requests ns = [] /\ State H d = active f ix M /\ r = Normal (accepted VUnit)
    | S _ => nested_terms i base sigma entry M f K a k ty ix ns (tau, ends k K (State H d) r)
    end) by (destruct w; [exact Nested|exact (proj1 Nested)]).
  pose proof (course_app _ _ _ _ _ _ _ _ _ _ _ Invoke (proj1 Body)) as Return.
  assert (Diff : b <> a).
  { intros ->. pose proof (proj1 (proj2 Keep)) as Term.
    rewrite (NativeCxxHeapLogic.fetch_cell _ _ _ _ Old) in Term. unfold v in Term.
    unfold enc_of_term in Term. discriminate Term. }
  pose proof (completed_view _ _ _ _ _ _ _ Lookup End) as View.
  pose proof (viewed_retained _ _ _ _ _ _ _ View Diff
    (retained_fresh _ _ _ _ _ _ _ _ Low Keep)) as Still.
  assert (Kept : variable_link a H D m slot root_id vt).
  { split; [exact Table|]. split; [exact Bound|].
    pose proof (bound_spares _ _ _ _ _ _ _ Lookup End) as Same.
    cbn [memory] in Same. rewrite Same,NativeCxxLogic.fetch_there; [exact Vars|].
    exact (Nat.lt_neq _ _ (NativeCxxLogic.fetch_root _ _ _ _ Vars Low)). }
  exists k,es,entry,ns,tau,H,d,r,cl.
  split; [exact Free|]. split; [exact Walk|]. split.
  { apply keep_course; [exact Invoke|intros [Bad|Bad]; discriminate]. }
  split; [exact Seen|]. split; [exact End|]. split; [exact Still|]. split; [exact Kept|]. split; [exact Body|]. split.
  { apply keep_course; [exact Return|destruct r; intros [Bad|Bad]; discriminate]. }
  split; [exact Back|]. split; [exact Walk455|]. split; [exact Schedule|]. split; [exact Terms|].
  assert (Across : followed first ((past ++ es) ++ ns)
    (response_point (actual i) tau own (replaced a cl d entry) k K r 0)).
  { pose proof (bound_complete (actual i) M f a ty w s ix h g cs Low Old Ty Apart OK Fit) as Complete.
    destruct (projected_members i sigma own entry 455 _ k K _ _ ns tau _ r
      ltac:(vm_compute;reflexivity) Complete Seen Walk455) as (events & Walked & Paid).
    exact (follow_part _ _ _ _ _ _ (follow_client _ _ _ _ _ Prior Walk) Walked Paid). }
  split; [exact Across|]. split.
  { apply Finish; [apply keep_course; [exact Return|destruct r; intros [Bad|Bad]; discriminate]|destruct r; exact Slot]. }
  split; [exact Post|]. destruct r as [value|err]; [|exact Result].
  destruct Result as [->|(err & -> & Error)].
  - destruct (Yes H d i tau own _ Back) as (fs & saved & Cost & Physical & Exit & At).
    pose proof (course_app _ _ _ _ _ _ _ _ _ _ _ Return (Exit pi)) as Steps.
    exists fs,saved. split; [exact Cost|]. left. split; [reflexivity|]. split; [exact Physical|].
    split; [exact (follow_client _ _ _ _ _ Across Physical)|]. split.
    { apply keep_course; [exact Steps|intros [Bad|Bad]; discriminate]. }
    split; [exact At|].
    destruct View as (Away & _ & _ & Current & fields & New).
    cbn [memory] in Away, Current, New.
    assert (Preserve : forall q val, root q <> a -> fetch M q = Some val -> fetch H q = Some val).
    { intros q val Ne Get. rewrite Away by exact Ne.
      rewrite NativeCxxLogic.fetch_there; [exact Get|].
      exact (Nat.lt_neq _ _ (NativeCxxLogic.fetch_root _ _ _ _ Get Low)). }
    rewrite NativeCxxLogic.fetch_there in Current by exact (Nat.lt_neq _ _ (Low _ _ Old)).
    rewrite Fuel in Current.
    set (U := NativeKernelLinearVariable.variable_registered St w s (Normalize.rfactors w s parts)).
    assert (Registered : NativeKernelLinear.builder_at H a ds limits G fuel U).
    { destruct Post as [[_ Good]|(err & Bad & _)].
      - rewrite Length in Good. exact Good.
      - discriminate Bad. }
    assert (InRange : ix < List.length (Linear.svars U)).
    { unfold U, NativeKernelLinearVariable.variable_registered. rewrite Linear.vars_bound.
      cbn [Linear.svars Linear.with_var Linear.with_varmap]. rewrite length_app. cbn [List.length]. lia. }
    split; [exact Registered|]. split; [exact InRange|].
    eapply select_definition_read; [exact Steps|exact At|exact Still|exact Link|exact Kept|
      exact (Preserve _ _ Other Factors)|exact Proper|exact (Preserve _ _ Apart Ty)|
      exact (Preserve _ _ Neq Index)|exact Fit|exact New|exact Current|exact Small|exact OK|exact Fits|
      exact Registered|exact InRange|exact (follow_client _ _ _ _ _ Across Physical)|exact Finish|exact Slot].
  - destruct (No H d err Error i tau own _ Back) as (fs & saved & Cost & Physical & Exit & At).
    exists fs,saved. split; [exact Cost|]. right. exists err.
    split; [reflexivity|]. split; [exact Error|]. split.
    + exact (retained_fresh _ _ _ _ _ _ _ _ (running_below _ _ _ _ _ _ _ _ Back) Still).
    + split; [exact Physical|]. split; [exact (follow_client _ _ _ _ _ Across Physical)|].
      split; [|exact At].
      apply keep_course; [eapply course_app; [exact Return|exact (Exit _)]|intros [Bad|Bad]; discriminate].
Qed.

Lemma advance_bound : forall i origin pre base first past sigma own held M f ix a b h g cs K index key frame t ty factors
    kind cur test ok bad result yes no rest cont ret w s parts fuel
    cq A B method j gq tree dt pending D m slot root_id vt old gen ds limits G St stamp close,
  let v := enc_of_term (Normalize.rfactors w s parts) in
  let conversion := conversion_branch test ok bad in
  let pi := table_reply i base in
  let tail := SSeq (division_selection conversion result yes no) rest in
  let run := with_bound a index key frame t ty factors kind cur tail cont ret (at_cell b) f in
  let area := Site (divisions_field a) cq A B method j in
  followed first past (at_host i sigma own held run K) ->
  source i pi origin pre (sigma,Running run K (active f ix M)) ->
  shown i sigma own held run K (active f ix M) ->
  retained a tree pending b v M -> linked area old gq tree dt gen ->
  NativeCxxLogic.below f M -> lookup a M = Some (Cell g (around h cs)) ->
  fetch M ty = Some (type_value w s) -> root ty <> a -> fits_index ix ->
  fetch M factors = Some (factor_vector parts) -> root factors <> a -> NativeCxxValue.path factors <> [] ->
  fetch M index = Some (V_index ix) -> root index <> a -> variable_link a M D m slot root_id vt ->
  fetch M (NativeCxxValue.member (at_cell a) F_fuel_) = Some (enc_fuel fuel) -> (Z.of_nat fuel < 4294967296)%Z ->
  Syntax.int_ty_ok w s = true -> NativeKernelTrees.term_fits (Normalize.rfactors w s parts) ->
  NativeKernelLinear.builder_at M a ds limits G fuel (indexed_state St w s (Normalize.rfactors w s parts)) ->
  ix = List.length (Linear.svars St) ->
  resumes i origin stamp close -> In (S stamp) (NativeUnrBufferStack.automatics K) ->
  bound_transition i origin pre base first past sigma own held M f ix a b h K index key frame t ty factors
    kind cur test ok bad result yes no rest cont ret w s parts fuel cq A B method j gq tree dt pending D m slot root_id vt ds limits G St close.
Proof.
  intros * H0 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 Path.
  exact (advance_bound_read i origin pre base first past sigma own held M f ix a b h g cs K
    index key frame t ty factors kind cur test ok bad result yes no rest cont ret w s
    parts fuel cq A B method j gq tree dt pending D m slot root_id vt old gen ds limits G
    St stamp close H0 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 (factor_field own factors
    Path)).
Qed.

Definition variable_suffix i origin pre base first past sigma own held M f ix a b h K index key frame t ty factors
    kind cur test ok bad result yes no rest cont ret w s parts fuel cq A B method j gq tree dt pending D m slot root_id vt
    ds limits G St (close : closing) :=
  let v := enc_of_term (Normalize.rfactors w s parts) in
  let conversion := conversion_branch test ok bad in
  let pi := table_reply i base in
  let tail := SSeq (division_selection conversion result yes no) rest in
  let c := after_variables a index key frame t ty factors kind cur tail cont ret (at_cell b) in
  let initial := at_host i sigma own held c K in
  let F := Automatic f :: K in
  let resume := with_bound a index key frame t ty factors kind cur tail cont ret (at_cell b) f in
  let call := single_call f index resume in
  let called := (sigma,Running call F (tick (born (enc_expression [] 0) (State M f)))) in
  exists es entry ns saved events prior answer,
    let invoke := at_host i sigma own entry call F in
    let trace := (pre ++ es) ++ ns in
    requests es = [] /\ host_walk initial es invoke /\
    through_call i origin pi (pre ++ es) called /\ client_at i invoke called /\
    let '(u,r) := single_result i M f ix in
    let target := (sigma, ends (fun _ => resume) F u r) in
    let returned := response_point (actual i) sigma own saved (fun _ => resume) F r 0 in
    term_delivery i base sigma own entry M f F index ix resume u r ns saved events prior answer /\
    physical_path initial (es ++ events) returned /\
    followed first ((past ++ es) ++ ns) returned /\
    through_call i origin pi trace target /\
    retained a tree pending b v (memory u) /\
    close base trace target /\
    match r with
    | Thrown e => caused (actual i) ns e
    | Normal _ =>
        bound_transition i origin trace base first ((past ++ es) ++ ns) sigma own saved M f ix a b h F index key frame t ty factors
          kind cur test ok bad result yes no rest cont ret w s parts fuel cq A B method j gq tree dt pending D m slot root_id vt ds limits G St close /\
        match w with
        | 0 => True
        | S _ => paired_insertions i origin trace base sigma (term_store f M) M f F a ty index ix ns /\
                 bound_tables i origin trace base sigma own (term_store f M) M f F a ty index ix ns
        end
    end.

(* The successful variable-map return is the only client input. The
   local singleton, both calls of constrain, the restored caller and
   the nested calls need no further host witnesses. *)
Theorem continue_variable_read : forall i origin pre base first past sigma own held M f ix a b h g cs K
    index key frame t ty factors kind cur test ok bad result yes no rest cont ret
    w s parts fuel cq A B method j gq tree dt pending D m slot root_id vt old gen ds limits G St stamp close,
  let v := enc_of_term (Normalize.rfactors w s parts) in
  let conversion := conversion_branch test ok bad in
  let pi := table_reply i base in
  let tail := SSeq (division_selection conversion result yes no) rest in
  let c := after_variables a index key frame t ty factors kind cur tail cont ret (at_cell b) in
  let initial := at_host i sigma own held c K in
  let start := (sigma,Running c K (State M f)) in
  let area := Site (divisions_field a) cq A B method j in
  followed first past initial -> source i pi origin pre start -> client_at i initial start ->
  retained a tree pending b v M -> linked area old gq tree dt gen ->
  lookup a M = Some (Cell g (around h cs)) ->
  fetch M ty = Some (type_value w s) -> root ty <> a ->
  fetch M index = Some (V_index ix) -> root index <> a -> fits_index ix ->
  fetch M factors = Some (factor_vector parts) -> root factors <> a -> NativeUnrBufferHost.whole own factors = false ->
  variable_link a M D m slot root_id vt ->
  fetch M (NativeCxxValue.member (at_cell a) F_fuel_) = Some (enc_fuel fuel) -> (Z.of_nat fuel < 4294967296)%Z ->
  Syntax.int_ty_ok w s = true -> NativeKernelTrees.term_fits (Normalize.rfactors w s parts) ->
  NativeKernelLinear.builder_at M a ds limits G fuel (indexed_state St w s (Normalize.rfactors w s parts)) ->
  ix = List.length (Linear.svars St) ->
  resumes i origin stamp close -> In (S stamp) (NativeUnrBufferStack.automatics K) ->
  variable_suffix i origin pre base first past sigma own held M f ix a b h K index key frame t ty factors
    kind cur test ok bad result yes no rest cont ret w s parts fuel cq A B method j gq tree dt pending D m slot root_id vt ds limits G St close.
Proof.
  intros * Prior Before Client Keep Link Old Ty Apart Index Neq Fit Factors Other Proper Vars Fuel Small OK Fits Model Length Finish Slot.
  unfold variable_suffix. cbv zeta.
  set (F := Automatic f :: K).
  set (resume := with_bound a index key frame t ty factors kind cur tail cont ret (at_cell b) f).
  pose proof (running_below _ _ _ _ _ _ _ _ Client) as Low.
  destruct (paired_single_call a index key frame t ty factors kind cur tail cont ret (at_cell b)
    K M f i sigma own held Client) as (es & entry & Free & Walk & Path & Seen).
  pose proof (course_app _ _ _ _ _ _ _ _ _ _ _ Before (Path pi)) as Invoke.
  pose proof (singleton_member i base sigma own entry M f F index ix resume Low Index Fit Seen) as Answer.
  unfold single_result in Answer |- *.
  destruct (serve (actual i) (S (S f)) 0 (row_need T_terms)) as [err|] eqn:Serve.
  all: destruct Answer as (ns & saved & events & prior & answer & Delivery);
    pose proof Delivery as (Cost & Run & Back & Walk137 & Safe & Same & Steps & _ & _ & Table);
    pose proof (course_app _ _ _ _ _ _ _ _ _ _ _ Invoke (proj1 Run)) as Return;
    exists es,entry,ns,saved,events,prior,answer;
    split; [exact Free|]; split; [exact Walk|]; split;
    [apply keep_course; [exact Invoke|intros [Bad|Bad]; discriminate]|];
    split; [exact Seen|]; split; [exact Delivery|]; split;
    [eapply physical_join; [exact (physical_client _ _ _ Walk)|exact (physical_member _ _ _ _ _ Walk137)]|];
    pose proof (follow_part _ _ _ _ _ _ (follow_client _ _ _ _ _ Prior Walk)
      (physical_member _ _ _ _ _ Walk137) Same) as Across;
    split; [exact Across|]; split; [apply keep_course; [exact Return|intros [Bad|Bad]; discriminate]|];
    split; [exact (retained_fresh _ _ _ _ _ _ _ _ Low Keep)|];
    split; [exact (Finish _ _ _ (keep_course _ _ _ _ _ Return ltac:(intros [Bad|Bad]; discriminate)) (or_intror Slot))|].
  - exists (S (S f)),0,(row_need T_terms). split; [apply asked_for; rewrite Cost; now left|exact Serve].
  - pose proof (advance_bound_read i origin ((pre ++ es) ++ ns) base first ((past ++ es) ++ ns) sigma own saved
      M f ix a b h g cs F index key frame t ty factors
      kind cur test ok bad result yes no rest cont ret w s parts fuel
      cq A B method j gq tree dt pending D m slot root_id vt old gen ds limits G St stamp close
      Across Return Back Keep Link Low Old Ty Apart Fit Factors Other Proper Index Neq Vars Fuel Small OK Fits Model Length Finish (or_intror Slot)) as Bound.
    split; [exact Bound|]. destruct w as [|w]; [exact I|].
    destruct Bound as (k & path & inside & full & picks & H & d & r & cell &
      Quiet & _ & _ & _ & _ & _ & _ & Body & Whole & Here & Returned & Schedule & Nested & _).
    change (serve (actual i) (S (S f)) 0 [Row (RInt (KU 32)) (RInt (KI 128))] = None) in Serve.
    rewrite Serve in Table,Steps.
    destruct Table as (-> & _ & tree' & Input & Rows & Cells).
    split.
    + eapply pair_emplacements; [exact Steps|exact Same|exact Input|exact Cells|exact Rows|
        exact Fit|exact Quiet|exact Whole|exact Body|exact Nested].
    + eapply finish_bound; [exact Steps|exact Same|exact Input|exact Cells|exact Rows|exact Fit|
        exact Quiet|exact Whole|exact Body|exact Here|exact Returned|exact Schedule|exact Nested].
Qed.

Theorem continue_variable : forall i origin pre base first past sigma own held M f ix a b h g cs K
    index key frame t ty factors kind cur test ok bad result yes no rest cont ret
    w s parts fuel cq A B method j gq tree dt pending D m slot root_id vt old gen ds limits G St stamp close,
  let v := enc_of_term (Normalize.rfactors w s parts) in
  let conversion := conversion_branch test ok bad in
  let pi := table_reply i base in
  let tail := SSeq (division_selection conversion result yes no) rest in
  let c := after_variables a index key frame t ty factors kind cur tail cont ret (at_cell b) in
  let initial := at_host i sigma own held c K in
  let start := (sigma,Running c K (State M f)) in
  let area := Site (divisions_field a) cq A B method j in
  followed first past initial -> source i pi origin pre start -> client_at i initial start ->
  retained a tree pending b v M -> linked area old gq tree dt gen ->
  lookup a M = Some (Cell g (around h cs)) ->
  fetch M ty = Some (type_value w s) -> root ty <> a ->
  fetch M index = Some (V_index ix) -> root index <> a -> fits_index ix ->
  fetch M factors = Some (factor_vector parts) -> root factors <> a -> NativeCxxValue.path factors <> [] ->
  variable_link a M D m slot root_id vt ->
  fetch M (NativeCxxValue.member (at_cell a) F_fuel_) = Some (enc_fuel fuel) -> (Z.of_nat fuel < 4294967296)%Z ->
  Syntax.int_ty_ok w s = true -> NativeKernelTrees.term_fits (Normalize.rfactors w s parts) ->
  NativeKernelLinear.builder_at M a ds limits G fuel (indexed_state St w s (Normalize.rfactors w s parts)) ->
  ix = List.length (Linear.svars St) ->
  resumes i origin stamp close -> In (S stamp) (NativeUnrBufferStack.automatics K) ->
  variable_suffix i origin pre base first past sigma own held M f ix a b h K index key frame t ty factors
    kind cur test ok bad result yes no rest cont ret w s parts fuel cq A B method j gq tree dt pending D m slot root_id vt ds limits G St close.
Proof.
  intros * H0 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 Path.
  exact (continue_variable_read i origin pre base first past sigma own held M f ix a b h g cs K
    index key frame t ty factors kind cur test ok bad result yes no rest cont ret w s
    parts fuel cq A B method j gq tree dt pending D m slot root_id vt old gen ds limits G
    St stamp close H0 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 (factor_field own factors
    Path)).
Qed.
