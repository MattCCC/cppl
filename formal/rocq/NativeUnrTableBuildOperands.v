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
From CppL Require Import NativeUnrTableSubtractLoop NativeUnrTableSubtractResult NativeUnrTableRangeSteps.
From CppL Require NativeUnrTablePathRepeat NativeKernelSubtractDiagnostic.
From CppL Require Import NativeUnrTableSubtractText NativeUnrTableSubtractRange.
From CppL Require Import NativeUnrTableNaturalInsert NativeUnrTableScaleMultiply NativeUnrTableScaleProduct NativeUnrTableScaleTurn.
From CppL Require Import NativeUnrTableScaleText NativeUnrTableSubtractCopy NativeUnrTableSubtractInvocation.
From CppL Require NativeUnrTableRegistrationRange.
From CppL Require Import NativeUnrTableFinishText.
From CppL Require Import NativeUnrTableBuildText NativeUnrTableBuildOwner NativeUnrTableBuildInvocation
  NativeUnrTableBuildNegated NativeUnrTableQueries NativeUnrTableScaleInvocation NativeUnrTableFinishInvocation
  NativeUnrTableRegistrationOwnership NativeUnrTableSubtractRelease.
From CppL Require NativeKernelOrderedTableRemovePure NativeUnrTableRegistrationReads.
From CppL Require Import NativeUnrTableBuildEmpty.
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
Local Abbreviation diagnostic_cost := NativeUnrTablePathRepeat.diagnostic_cost.

Definition ub_kind := ByValue (RExp (ROpt (RClass C_Expression)) (RClass C_CoreError)).
Definition ub_params this prim :=
  [("primitive",LRef (RClass C_Prim) prim);("this",LRef RAny this)].
Definition ub_slot env x init p :=
  let ty := declared_type kernel_names kernel_global kernel_tables division_scope
              (NativeUnrSource.declared env) RAny init in
  (x,LObj ty (at_cell p))::env.
Definition lhs_init := Eval vm_compute in
  match kernel_function 444 with
  | Some f => match fn_body f with Some (SBlock (SSeq (SDecl _ _ init) _)) => init | _ => IEq EThis end
  | None => IEq EThis end.
Definition rhs_init := Eval vm_compute in
  match kernel_function 444 with
  | Some f => match fn_body f with Some (SBlock (SSeq _ (SSeq _ (SSeq (SDecl _ _ init) _)))) => init
    | _ => IEq EThis end | None => IEq EThis end.
Definition lhs_env this prim l := ub_slot (ub_params this prim) "lhs" lhs_init l.
Definition rhs_env this prim l r := ub_slot (lhs_env this prim l) "rhs" rhs_init r.
Definition rhs_tail := Eval vm_compute in
  match kernel_function 444 with
  | Some f => match fn_body f with Some (SBlock (SSeq _ (SSeq _ (SSeq _ body)))) => body
    | _ => SSkip end | None => SSkip end.
Definition ub_body := Eval vm_compute in match rhs_tail with SSeq _ body => body | _ => SSkip end.
Definition ub_exit c := Leave (Leave (then_ (done c) (done CNext)
    (fun u => NativeUnrSource.returned ub_kind u Return))).
Definition from_rhs this prim l result :=
  let env := lhs_env this prim l in
  let ty := declared_type kernel_names kernel_global kernel_tables division_scope
               (NativeUnrSource.declared env) RAny rhs_init in
  NativeUnrLibrary.into kernel_layout RAny result (fun v =>
    NativeUnrSource.with_object kernel_tables kernel_marks None RAny v
      (fun a => run_statement ub_kind None (("rhs",LObj ty a)::env) rhs_tail (fun _ => done CNext))
      (fun c => Leave (then_ (done c) (done CNext)
         (fun u => NativeUnrSource.returned ub_kind u Return)))).
Definition ub_run this prim l r :=
  run_statement ub_kind None (rhs_env this prim l r) ub_body (fun _ => done CNext) ub_exit.
Definition ub_store l r lhs rhs x y M := held_sub r rhs y (held_sub l lhs x M).
Definition ub_stack l r ret K := Automatic r :: result_stack l ret K.

Lemma rhs_returned : forall E M this prim l r lhs rhs x y ret K,
  passage E [] (Running (from_rhs this prim l (successful rhs y))
     (result_stack l ret K) (State (held_sub l lhs x M) r))
    (Running (ub_run this prim l r) (ub_stack l r ret K) (State (ub_store l r lhs rhs x y M) (S r))).
Proof.
  intros. expose_source. apply pass_begin. expose_source.
  eapply pass_load; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|].
  expose_source. apply resting.
Qed.

Definition varying_init := Eval vm_compute in
  match ub_body with SSeq _ (SSeq _ (SSeq (SDecl _ _ init) _)) => init | _ => IEq EThis end.
Definition varying_tail := Eval vm_compute in
  match ub_body with SSeq _ (SSeq _ (SSeq _ body)) => body | _ => SSkip end.
Definition varying_env env p :=
  let ty := declared_type kernel_names kernel_global kernel_tables division_scope
    (NativeUnrSource.declared env) RPtr varying_init in
  ("varying",LObj ty p)::env.
Definition from_varying env p :=
  run_statement ub_kind None (varying_env env p) varying_tail (fun _ => done CNext)
    (fun c => Leave (ub_exit c)).
Definition varying_choice l r (lhs rhs : list (nat * Z)) :=
  if Nat.eqb (List.length lhs) 0 then Some (difference_at r)
  else if Nat.eqb (List.length rhs) 0 then Some (difference_at l) else None.
Lemma ub_left : forall M l r lhs rhs x y, l <> r ->
  fetch (ub_store l r lhs rhs x y M) (difference_at l) = Some (enc_expression lhs x).
Proof.
  intros * Diff. unfold ub_store,held_sub. rewrite NativeCxxLogic.fetch_there by exact Diff.
  unfold difference_at,fetch. cbn [root extend at_cell].
  rewrite NativeCxxHeapLogic.lookup_cons_eq. reflexivity.
Qed.
Lemma ub_right : forall M l r lhs rhs x y,
  fetch (ub_store l r lhs rhs x y M) (difference_at r) = Some (enc_expression rhs y).
Proof.
  intros. unfold ub_store,held_sub,difference_at,fetch.
  cbn [root extend at_cell]. rewrite NativeCxxHeapLogic.lookup_cons_eq. reflexivity.
Qed.
Local Opaque NativeCxxInteger.convert NativeUnrMarks.iterator_here NativeUnrMarks.table_here NativeUnrMarks.declared_class NativeUnrMarks.table_entry NativeUnrMarks.given_here.

Local Ltac fetch_slot :=
  cbn [tick born memory next root extend at_cell difference_at];
  first [exact (NativeCxxLogic.fetch_here _ _ _ [] _)
        | rewrite NativeCxxLogic.fetch_there by (cbn [root at_cell extend]; lia); fetch_slot].
Local Ltac lookup_slot :=
  cbn [tick born memory next root extend at_cell difference_at];
  first [exact (NativeCxxHeapLogic.lookup_cons_eq _ _ _)
        | rewrite NativeCxxHeapLogic.lookup_cons_ne by lia; lookup_slot].
Local Ltac read_slots :=
  repeat lazymatch goal with
    | |- passage _ _ (Running (Load (at_cell _) _) _ _) _ =>
        eapply pass_load; [fetch_slot|reflexivity|reflexivity|expose_source]
    | |- passage _ _ (Running (Part _ _ _) _ _) _ =>
        eapply pass_part; [lookup_slot|reflexivity|expose_source]
    end.

Local Lemma lhs_table : NativeUnrMarks.table_here kernel_marks division_scope
    (EArrow (EId "lhs" []) "terms") = true.
Proof. vm_compute. reflexivity. Qed.
Local Lemma rhs_table : NativeUnrMarks.table_here kernel_marks division_scope
    (EArrow (EId "rhs" []) "terms") = true.
Proof. vm_compute. reflexivity. Qed.
Local Lemma terms_empty : NativeUnrMarks.table_entry kernel_marks
    (NativeUnrMarks.Calls "empty") (NativeUnrSource.forms []) = Some 132%positive.
Proof. vm_compute. reflexivity. Qed.
Local Lemma lhs_plain : NativeUnrMarks.iterator_here kernel_marks division_scope (EId "lhs" []) = false.
Proof. vm_compute. reflexivity. Qed.
Local Lemma rhs_plain : NativeUnrMarks.iterator_here kernel_marks division_scope (EId "rhs" []) = false.
Proof. vm_compute. reflexivity. Qed.
Local Ltac empty_text table :=
  rewrite table; expose_source; rewrite terms_empty; expose_source.

Lemma varying_selected : forall i u sigma own M this prim l r lhs rhs x y F n D t H w,
  let N := ub_store l r lhs rhs x y M in
  l <> r ->
  fetch N (NativeCxxValue.member prim F_op) = Some (VEnum E_PrimOp 13) ->
  holds_terms (memory (blocks D)) t lhs ->
  NativeCxxLogic.below (next (blocks D)) (memory (blocks D)) ->
  holds_terms (memory (blocks H)) w rhs ->
  NativeCxxLogic.below (next (blocks H)) (memory (blocks H)) ->
  reads_to i u sigma own (ub_run this prim l r) F (State N n)
    (Begin (VPtr (varying_choice l r lhs rhs)) (from_varying (rhs_env this prim l r))) F (State N n).
Proof.
  intros * Distinct Get L Low R Bound.
  pose proof (ub_left M l r lhs rhs x y Distinct) as Fetch.
  pose proof (ub_right M l r lhs rhs x y) as Other.
  eapply reads_join.
  - apply reads_client. expose_source.
    do 2 (eapply pass_load; [exact Get|reflexivity|reflexivity|expose_source]).
    rewrite lhs_plain. expose_source. unfold N, ub_store, held_sub. read_slots.
    empty_text lhs_table. apply resting.
  - eapply reads_join; [exact (empty_at i u sigma own _ _ _ _ F _ n D t Fetch L Low)|].
    unfold varying_choice. destruct (Nat.eqb (List.length lhs) 0).
    + apply reads_client. expose_source. unfold N, ub_store, held_sub. read_slots. apply resting.
    + eapply reads_join.
      * apply reads_client. expose_source. rewrite rhs_plain. expose_source.
        unfold N, ub_store, held_sub. read_slots. empty_text rhs_table. apply resting.
      * eapply reads_join; [exact (empty_at i u sigma own _ _ _ _ F _ n H w Other R Bound)|].
        destruct (Nat.eqb (List.length rhs) 0); apply reads_client; expose_source;
          unfold N, ub_store, held_sub; read_slots; apply resting.
Qed.

Definition ub_decl env decl k (result : rv) :=
  match decl with
  | SSeq (SDecl _ x init) rest =>
      let ty := declared_type kernel_names kernel_global kernel_tables division_scope
                    (NativeUnrSource.declared env) RAny init in
      NativeUnrLibrary.into kernel_layout RAny result (fun v =>
        NativeUnrSource.with_object kernel_tables kernel_marks None RAny v
          (fun a => run_statement ub_kind None ((x,LObj ty a)::env) rest (fun _ => done CNext)) k)
  | _ => Stuck Control
  end.
Definition ub_product := Eval vm_compute in match varying_tail with SSeq _ body => body | _ => SSkip end.
Definition product_cont env n :=
  ub_decl (varying_env env (at_cell n)) ub_product (fun c => Leave (ub_exit c)).
Definition varying_store n p (M:list (nat * cell)) := (n,Cell 0 (VPtr p)) :: M.

Local Ltac both_reads digit :=
  assert (Pick : digit mod 2 = 0 \/ digit mod 2 = 1)
    by (pose proof (Nat.mod_upper_bound digit 2 ltac:(discriminate)); lia);
  lazymatch goal with |- context [in_any_order digit ?us _ _] =>
    let head := eval hnf in us in
    let args := lazymatch head with ?x :: ?tail =>
       let rest := eval hnf in tail in
       lazymatch rest with ?y :: ?endargs => constr:([x;y]) end end in
    change us with args
  end;
  unfold in_any_order; cbn [map List.length NativeCxxOperands.indexed NativeCxxOperands.ordered];
  destruct Pick as [-> | ->]; cbn [NativeCxxOperands.taken_out].

Definition ub_add := Eval vm_compute in match ub_body with
  SSeq (SIf _ _ _ (SBlock branch) _) _ => branch | _ => SSkip end.
Definition ub_more := Eval vm_compute in match ub_body with SSeq _ body => body | _ => SSkip end.
Definition ub_minus := Eval vm_compute in match ub_more with
  SSeq (SIf _ _ _ (SBlock branch) _) _ => branch | _ => SSkip end.
Definition ub_times := Eval vm_compute in match ub_more with SSeq _ body => body | _ => SSkip end.
Definition op_exit env rest c :=
  then_ (done c) (done CNext)
    (fun u => then_ (done u) (run_statement ub_kind None env rest (fun _ => done CNext)) ub_exit).
Definition opposite_cont env := ub_decl env ub_add (op_exit env ub_more).
Definition difference_cont env := ub_decl env ub_minus (op_exit env ub_times).
Definition opposite_init := Eval vm_compute in
  match ub_add with SSeq (SDecl _ _ init) _ => init | _ => IEq EThis end.
Definition ub_sum := Eval vm_compute in match ub_add with SSeq _ (SSeq _ body) => body | _ => SSkip end.
Definition sum_cont env n :=
  ub_decl (ub_slot env "opposite" opposite_init n) ub_sum
    (fun c => Leave (op_exit env ub_more c)).

Lemma opposite_operands : forall E M this prim l r lhs rhs x y F n,
  let N := ub_store l r lhs rhs x y M in
  fetch N (NativeCxxValue.member prim F_op) = Some (VEnum E_PrimOp 11) ->
  passage E [] (Running (ub_run this prim l r) F (State N n))
    (Running (Invoke 461 [RLoc (difference_at r)] (opposite_cont (rhs_env this prim l r))) F (State N n)).
Proof.
  intros * Get. expose_source.
  eapply pass_load; [exact Get|reflexivity|reflexivity|expose_source].
  unfold N, ub_store, held_sub. read_slots. apply resting.
Qed.
Lemma difference_operands : forall E M this prim l r lhs rhs x y F n,
  let N := ub_store l r lhs rhs x y M in
  l <> r ->
  fetch N (NativeCxxValue.member prim F_op) = Some (VEnum E_PrimOp 12) ->
  passage E [] (Running (ub_run this prim l r) F (State N n))
    (Running (Invoke 462 [RLoc (difference_at l); RLoc (difference_at r)]
     (difference_cont (rhs_env this prim l r))) F (State N (S n))).
Proof.
  intros * Diff Get. expose_source.
  do 2 (eapply pass_load; [exact Get|reflexivity|reflexivity|expose_source]).
  unfold N,ub_store,held_sub. apply pass_order. intro digit. cbv beta. both_reads digit.
  all: expose_source; read_slots; apply resting.
Qed.
Lemma sum_operands : forall E M this prim l r lhs rhs x y F n rs z,
  let N := ub_store l r lhs rhs x y M in
  let env := rhs_env this prim l r in
  l < r -> r < n ->
  passage E [] (Running (opposite_cont env (successful rs z)) F (State N n))
    (Running (Invoke 462 [RLoc (difference_at l); RLoc (difference_at n)] (sum_cont env n))
      (Automatic n :: F) (State (held_sub n rs z N) (S (S n)))).
Proof.
  intros * Low Fresh. expose_source. apply pass_begin. expose_source. read_slots.
  unfold N,ub_store,held_sub. apply pass_order. intro digit. cbv beta. both_reads digit.
  all: expose_source; read_slots; apply resting.
Qed.

Definition ub_success v :=
  Normal (RVal (VExp (ROpt (RClass C_Expression)) (RClass C_CoreError) true v)).
Definition ub_none := ub_success (VOpt (RClass C_Expression) None).
Lemma varying_none : forall E M this prim l r lhs rhs x y n ret K,
  let N := ub_store l r lhs rhs x y M in
  passage E [] (Running (Begin (VPtr None) (from_varying (rhs_env this prim l r)))
       (ub_stack l r ret K) (State N n))
    (ends ret K (State M (S n)) ub_none).
Proof.
  intros. apply pass_begin. expose_source. read_slots.
  do 3 (apply pass_leave; expose_source).
  step_control. apply resting.
Qed.

Lemma product_operands : forall i u sigma own M this prim l r lhs rhs x y F n D t p,
  let base := ub_store l r lhs rhs x y M in
  let R := varying_store n (Some p) base in
  let env := rhs_env this prim l r in
  let factor := if Nat.eqb (List.length lhs) 0 then x else y in
  l < r -> r < n ->
  holds_terms (memory (blocks D)) t lhs ->
  NativeCxxLogic.below (next (blocks D)) (memory (blocks D)) ->
  fits_wide x -> fits_wide y ->
  reads_to i u sigma own (Begin (VPtr (Some p)) (from_varying env)) F (State base n)
     (Invoke 454 [RLoc p; RVal (V_wide factor)] (product_cont env n)) (Automatic n :: F) (State R (S (S n))).
Proof.
  intros * Early Fresh Held Low WideX WideY.
  assert (Fetch : fetch R (difference_at l) = Some (enc_expression lhs x)).
  { unfold R,varying_store. rewrite NativeCxxLogic.fetch_there; [apply ub_left; lia|change (l<>n); lia]. }
  assert (Other : fetch R (difference_at r) = Some (enc_expression rhs y)).
  { unfold R,varying_store. rewrite NativeCxxLogic.fetch_there; [apply ub_right|change (r<>n); lia]. }
  eapply reads_join.
  { apply reads_client. apply pass_begin. expose_source. read_slots. apply resting. }
  apply reads_either_order. intro digit. cbv beta. both_reads digit.
  all: eapply reads_join;
    [apply reads_client; expose_source; read_slots; rewrite lhs_plain; expose_source;
     unfold base, ub_store, held_sub; read_slots; empty_text lhs_table; apply resting|].
  all: eapply reads_join;
    [exact (empty_at i u sigma own _ _ _ _ (Automatic n :: F) _ (S (S n)) D t Fetch Held Low)|].
  all: apply reads_client; unfold factor.
  all: destruct (Nat.eqb (List.length lhs) 0); expose_source;
    [rewrite lhs_plain | rewrite rhs_plain].
  all: expose_source.
  all: unfold R,varying_store,base,ub_store,held_sub.
  all: read_slots.
  all: eapply pass_load; [eapply NativeCxxLogic.fetch_member; [first [exact Fetch|exact Other]|reflexivity]|reflexivity|reflexivity|expose_source].
  all: read_slots.
  all: lazymatch goal with |- passage _ _ (Running (Invoke ?id _ _) _ _) _ => change id with 454%positive end.
  all: rewrite ?(NativeCxxInteger.convert_in_kind _ _ (proj2 (NativeKernelLinear.wide_in_kind x) WideX)),
               ?(NativeCxxInteger.convert_in_kind _ _ (proj2 (NativeKernelLinear.wide_in_kind y) WideY)); apply resting.
Qed.
