(* Invocation, range guard and return of Builder::static_range. *)
From Stdlib Require Import List String Bool ZArith Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxSemantics
  NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelInterface NativeKernelLinearState NativeKernelOrderedTable
  NativeUnrTarget NativeUnrMachine NativeUnrLibrary NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform
  NativeUnrKernelMembers NativeUnrPlatforms NativeUnrBufferMachine NativeUnrTableStored
  NativeUnrTableMachine NativeUnrTableTree NativeUnrTableLogic NativeUnrTableSearch NativeUnrTableAgreement
  NativeUnrTablePickedHost NativeUnrTableCallbacks NativeUnrTableProjection NativeUnrTablePicks
  NativeUnrSpecialSource NativeUnrSpecialCode NativeUnrTableQuestions NativeUnrTableMembers
  NativeUnrTableSites NativeUnrTableCode NativeUnrTableTurns.
From CppL Require Syntax NativeCxxLogic NativeCxxHeapLogic NativeKernelLinear NativeKernelTrees NativeKernelValues NativeKernelLinearMembers
  NativeUnrBufferEndpoint NativeUnrBufferHost NativeUnrBufferEvidence NativeKernelLinearRanges
  NativeUnrBufferJoin NativeUnrBufferSteps NativeUnrBufferSource NativeUnrBufferClient
  NativeCxxOperands NativeUnrMarks NativeUnrRun NativeUnrRunWithin NativeUnrSource
  NativeUnrTableInsert NativeUnrTableStack NativeUnrTableStable NativeKernelLinearValues NativeUnrOpaque
  NativeUnrTableRank NativeUnrTableValues NativeCxxInteger NativeCxxMaps NativeUnrTableBound NativeCxxOrderBridge NativeUnrCalls NativeUnrBufferTags.
From CppL Require Import NativeUnrTableDispatch NativeUnrTableSource
  NativeUnrTablePathStep NativeUnrTableClientPath NativeUnrTableRangeSteps.
From CppL Require Import NativeUnrTableSubtractRange NativeUnrTableSubtractText NativeUnrTableSubtractCopy NativeUnrTableQueries.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

From CppL Require Import NativeUnrTableBuildEmpty NativeUnrTableArguments
  NativeUnrTableRegistrationConstrain NativeUnrTableScaleMultiply NativeUnrTableNatural NativeUnrTableIterators.
From CppL Require Import NativeUnrTableStaticTypes NativeUnrTableStaticSites NativeUnrTableSubtractLoop NativeUnrTableIndexGuard.
From CppL Require Linear.
From CppL Require NativeKernelCells NativeKernelLinearStatic NativeKernelLinearConstraints.
Import BodySteps.

Local Abbreviation kernel_marks := NativeUnrRun.kernel_marks.
Local Opaque NativeUnrMarks.table_here NativeUnrMarks.table_entry NativeUnrMarks.iterator_here NativeCxxInteger.convert.

Definition static_kind := ByValue (ROpt (RPair (RInt (KI 128)) (RInt (KI 128)))).
Definition static_rows := EMember (EId "expression" []) "terms".
Definition static_text := Eval vm_compute in
  match kernel_function 446 with
  | Some f => match fn_body f with
    | Some (SBlock (SSeq _ (SSeq _ (SSeq (SForRange _ _ _ a) b)))) => (a,b)
    | _ => (SSkip,SSkip) end
  | None => (SSkip,SSkip) end.
Definition static_env n this p :=
  [("greatest",LObj (RInt (KI 128)) (at_cell (S n))); ("least",LObj (RInt (KI 128)) (at_cell n));
   ("expression",LRef (RClass C_Expression) p); ("this",LRef RAny this)].
Definition static_body n this p donor :=
  NativeUnrSource.declare_names kernel_layout division_scope (TyRef (TyConst TyAuto))
    ["variable";"coefficient"] (RLoc donor) (static_env n this p)
    (fun scope => run_statement static_kind None scope (fst static_text) (fun _ => done CNext)).
Definition static_return c := Leave (Leave (then_ (done c) (done CNext)
  (fun u => NativeUnrSource.returned static_kind u Return))).
Definition static_tail n this p c :=
  match c with
  | CNext => run_statement static_kind None (static_env n this p)
      (snd static_text) (fun _ => done CNext)
  | _ => done c
  end static_return.
Definition start_terms n this p :=
  NativeUnrSource.range_from kernel_marks division_scope static_rows (RLoc (terms_member p))
    (static_body n this p) (static_tail n this p).
Definition static_store (n : nat) M lo hi :=
  (S n,Cell 0 (V_wide hi)) :: (n,Cell 0 (V_wide lo)) :: M.
Definition static_frames n ret K := Automatic (S n) :: Automatic n :: Caller ret :: K.


Definition static_option choice := RVal (VOpt (RPair (RInt (KI 128)) (RInt (KI 128)))
  (option_map (fun p => VPair (V_wide (fst p)) (V_wide (snd p))) choice)).
Lemma static_leave : forall E M n this p lo hi f ret K,
  passage E [] (Running (static_tail n this p CNext) (static_frames n ret K) (State (static_store n M lo hi) f))
    (Running (ret (static_option (Some (lo,hi)))) K (State M f)).
Proof.
  intros. expose_source.
  eapply pass_load with (v:= V_wide lo);
    [unfold fetch; cbn [memory static_store root at_cell lookup];
     rewrite Nat.eqb_refl, (proj2 (Nat.eqb_neq n (S n)) ltac:(lia)); reflexivity|reflexivity|reflexivity|].
  expose_source. eapply pass_load with (v:= V_wide hi);
    [unfold fetch; cbn [memory static_store root at_cell lookup];
     rewrite Nat.eqb_refl; reflexivity|reflexivity|reflexivity|].
  expose_source. apply pass_leave. apply pass_leave. step_control. apply resting.
Qed.

Definition static_vector this := NativeCxxValue.member (NativeCxxValue.member this F_system_) F_variables.
Definition static_variable this gen ix := extend gen (static_vector this) (PIdx ix).
Definition static_narrow this := NativeCxxValue.member this F_ranges_.
Definition static_failed (ret : control -> command) := ret (CReturn (static_option None)).


Definition after_known := Eval vm_compute in
  match fst static_text with SBlock (SSeq _ (SSeq _ (SSeq _ more))) => more | _ => SSkip end.
Definition known_names n a p donor known :=
  [("known", LRef (RClass C_ArithmeticVariable) known);
   ("coefficient", LRef RAny (coefficient_field donor));
   ("variable", LRef RAny (variable_field donor))] ++ static_env n (at_cell a) p.
Definition static_found n a p donor known ret (result : rv) :=
  let env := known_names n a p donor known in
  match after_known with
  | SSeq (SDecl _ x init) rest =>
      let ty := declared_type kernel_names kernel_global kernel_tables division_scope
                    (NativeUnrSource.declared env) RAny init in
      NativeUnrLibrary.into kernel_layout RAny result (fun v =>
        NativeUnrSource.with_object kernel_tables kernel_marks None RAny v
          (fun q => run_statement static_kind None ((x,LObj ty q)::env) rest (fun _ => done CNext))
          (fun c => then_ (done c) (done CNext) ret))
  | _ => Stuck Control
  end.
Definition static_checked vs ix n a p donor known ret :=
  match nth_error vs ix with
  | Some x =>
      match Linear.arole x with
      | Linear.RValue => Invoke 135 [RLoc (static_narrow (at_cell a));RLoc (variable_field donor)]
          (static_found n a p donor known ret)
      | Linear.RWrap => static_failed ret
      end
  | None => static_failed ret
  end.
Definition known_rows vs hints :=
  map (fun p => enc_avar (fst p) (snd p)) (combine vs hints).

Lemma range_marked : NativeUnrMarks.table_here kernel_marks division_scope (EId "ranges_" []) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma static_gate : forall E M c n a p donor ix coef vs hints cons disj ret K cl,
  let vars := known_rows vs hints in let known := static_variable (at_cell a) (generation cl) ix in
  lookup a M = Some cl -> fetch M donor = Some (VPair (V_index ix) (V_wide coef)) ->
  fetch M (member (at_cell a) F_system_) = Some (enc_system vars cons disj) ->
  List.length hints = List.length vs -> fits_index ix -> fits_size (List.length vs) ->
  passage E [] (Running (static_body n (at_cell a) p donor ret) K (State M c))
    (Running (static_checked vs ix n a p donor known ret) K (State M (S c))).
Proof.
  intros * Header Pair Sys Length Ix Bounds.
  pose proof (NativeCxxLogic.fetch_member _ _ F_variables _ (VVec (RClass C_ArithmeticVariable) vars) Sys eq_refl) as Vars.
  assert (Len : List.length vars = List.length vs)
    by (unfold vars, known_rows; rewrite length_map, length_combine, Length, Nat.min_id; reflexivity).
  assert (Size : fits_size (List.length vars)) by (rewrite Len; exact Bounds).
  pose proof (NativeCxxLogic.fetch_member _ _ F_first _ (V_index ix) Pair eq_refl) as Read.
  expose_source. eapply pass_load; [exact Pair|reflexivity|reflexivity|]. expose_source.
  apply pass_order. intro order. cbv beta. binary_arguments. expose_source.
  apply pass_remember. expose_source.
  assert (Mark : NativeUnrMarks.table_here kernel_marks division_scope
      (EMember (EId "system_" []) "variables") = false) by (vm_compute; reflexivity).
  rewrite Mark. expose_source. eapply pass_peek; [exact Sys|reflexivity|]. expose_source. eapply pass_inside_load; [exact Vars|reflexivity|discriminate|].
  expose_source. apply pass_unchanged; [reflexivity|].
  expose_source. eapply pass_load; [exact Read|reflexivity|reflexivity|]. expose_source.
  change (Z.max 32 64) with 64%Z.
  assert (Ix64 : fits_size ix) by (unfold fits_size, fits_index in *; lia).
  rewrite (size_converted _ Ix64),(size_converted _ Size).
  destruct (Z.leb_spec (Z.of_nat (List.length vars)) (Z.of_nat ix)) as [Out|In].
  - unfold static_checked. rewrite (proj2 (nth_error_None vs ix) ltac:(lia)). expose_source. apply resting.
  - expose_source. eapply pass_peek; [exact Sys|reflexivity|]. expose_source.
    rewrite Mark. expose_source. eapply pass_inside_load; [exact Vars|reflexivity|discriminate|]. expose_source.
    eapply pass_load; [exact Read|reflexivity|reflexivity|]. expose_source.
    rewrite NativeKernelLinearStatic.index_of_nat. expose_source.
    eapply pass_inside_load; [exact Vars|reflexivity|discriminate|]. expose_source.
    rewrite (proj2 (Nat.ltb_lt ix (List.length vars)) ltac:(lia)). expose_source.
    eapply pass_part; [exact Header|reflexivity|]. expose_source.
    destruct (nth_error vs ix) as [x|] eqn:Here; [|apply nth_error_None in Here; lia].
    destruct (nth_error hints ix) as [hint|] eqn:Hint; [|apply nth_error_None in Hint; lia].
    assert (KnownRead : fetch M known = Some (enc_avar x hint)).
    { eapply NativeCxxLogic.fetch_extend; [exact Header|exact Vars|].
      cbn [step_get]. unfold vars,known_rows. rewrite nth_error_map,
        (NativeKernelLinearStatic.nth_combine _ _ _ _ _ _ _ Here Hint). reflexivity. }
    eapply pass_peek; [exact KnownRead|reflexivity|]. expose_source.
    pose proof (NativeCxxLogic.fetch_member _ _ F_role _ (VEnum E_VariableRole (role_number (Linear.arole x))) KnownRead eq_refl) as Role.
    eapply pass_load; [exact Role|reflexivity|reflexivity|]. expose_source.
    unfold static_checked. rewrite Here. destruct (Linear.arole x) eqn:Which; [|expose_source;apply resting].
    expose_source. rewrite range_marked. expose_source. rewrite find_entry. apply resting.
Qed.

(* Reducing the resolver twice under all pending continuations is
   expensive. Normalize the two local type lookups in isolation. *)

Local Opaque NativeCxxSemantics.local_type.
Local Ltac wide_type :=
  expose_source;
  lazymatch goal with |- context [local_type kernel_names ?sc ?env (TyName "Wide" [])] =>
    let T := fresh "WideType" in
    assert (T : local_type kernel_names sc env (TyName "Wide" []) = Some (RInt (KI 128)))
      by (vm_compute; reflexivity);
    rewrite T; clear T; expose_source
  end.

Lemma static_entry : forall E M n this p rs z ret K,
  NativeCxxLogic.below n M -> fetch M p = Some (enc_expression rs z) -> fits_wide z ->
  passage E [] (Running (Invoke 446 [RLoc this;RLoc p] ret) K (State M n))
    (Running (start_terms n this p) (static_frames n ret K) (State (static_store n M z z) (S (S n)))).
Proof.
  intros * Low Read Fits. nested_call. expose_source.
  eapply pass_peek; [exact Read|reflexivity|]. wide_type.
  pose proof (NativeCxxLogic.fetch_member _ _ F_constant _ (V_wide z) Read eq_refl) as Constant.
  eapply pass_load; [exact Constant|reflexivity|reflexivity|]. expose_source.
  pose proof (NativeCxxInteger.convert_in_kind _ _ (proj2 (NativeKernelLinear.wide_in_kind z) Fits)) as Same.
  rewrite Same. apply pass_begin. wide_type.
  eapply pass_load; [cbn [born memory next]; rewrite NativeCxxLogic.fetch_there by
    exact (Nat.lt_neq _ _ (NativeCxxLogic.fetch_root _ _ _ _ Read Low)); exact Constant|reflexivity|reflexivity|].
  expose_source. rewrite Same. apply pass_begin. apply resting.
Qed.
