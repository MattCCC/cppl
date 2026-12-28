(* Builder::variable and Builder::define_division at the marked call.
   Keep the copy, the version of the selected variant, the order of
   each comparison, and the lifetime of the recursion guard. *)
From Stdlib Require Import List String Bool ZArith Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxSemantics
  NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelInterface NativeKernelLinearState NativeKernelOrderedTable
  NativeUnrTarget NativeUnrMachine NativeUnrLibrary NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform
  NativeUnrKernelMembers NativeUnrPlatforms NativeUnrBufferMachine NativeUnrTableStored
  NativeUnrTableLogic NativeUnrTableSearch NativeUnrTableAgreement NativeUnrTableCallbacks
  NativeUnrTablePickedDivisions NativeUnrTablePickedHost NativeUnrTableProjection NativeUnrTablePicks
  NativeUnrTableBuilder NativeUnrTableBirth NativeUnrTableArguments NativeUnrTableDepth NativeUnrTableRegistration.
From CppL Require Syntax NativeCxxLogic NativeCxxOperands NativeCxxInteger NativeKernelLinear NativeKernelValues
  NativeKernelTrees NativeUnrTableTurns NativeUnrBufferAgreement NativeUnrBufferEndpoint
  NativeUnrBufferHost NativeUnrBufferClient NativeUnrBufferEvidence NativeUnrBufferClosures
  NativeUnrTableStable NativeKernelLinearRanges
  NativeUnrRun NativeUnrRunWithin NativeUnrSource NativeUnrMarks NativeKernelProjectionApart NativeCxxHeapLogic.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation host_walk := (walk NativeUnrBufferEndpoint.point event NativeUnrBufferEndpoint.stepP).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Abbreviation source i pi := (course drawing reply event count (stepping i) pi).
Local Abbreviation fuel_place a := (NativeCxxValue.member (at_cell a) F_fuel_).
Local Abbreviation counter a := (NativeKernelLinearRanges.fuel_place a).
Local Abbreviation pushed_frame := NativeKernelLinearRanges.scope_object.

Definition term_local := SDecl (TyConst (TyName "Term" [])) "term"
  (IEq (EMember (EId "key" []) "term")).
Definition primitive_local := SDecl (TyPtr (TyConst TyAuto)) "primitive"
  (IEq (ECall (EId "std::get_if" [TyName "Prim" []])
    [EUn UAddr (EMember (EId "term" []) "node")])).
Definition primitive_condition := CExpr
  (EBin BLogAnd (EBin BLogAnd
    (EBin BEq (ECall (EMember (EId "factors" []) "size") []) (EInt 1 SufNone))
    (EBin BNe (EId "primitive" []) ENull))
    (EBin BEq (EArrow (EId "primitive" []) "type") (EId "type" []))).
Definition has_op name := EBin BEq (EArrow (EId "primitive" []) "op") (EId name []).
Definition has_arity n := EBin BEq
  (ECall (EMember (EArrow (EId "primitive" []) "arguments") "size") []) (EInt n SufNone).
Definition division_selection conversion result yes no :=
  SIf false primitive_local primitive_condition
    (SBlock (SIf false SSkip
      (CExpr (EBin BLogAnd (has_op "PrimOp::Convert") (has_arity 1))) conversion
      (SIf false SSkip
        (CExpr (EBin BLogAnd (EBin BLogOr (has_op "PrimOp::Quotient") (has_op "PrimOp::Remainder"))
                             (has_arity 2)))
        (SBlock (SIf false
          (SDecl TyAuto "defined" (IEq
            (ECall (EMethod EThis true 89 449) [EUn UDeref (EId "primitive" [])])))
          result yes no)) SSkip))) SSkip.

Definition selector_inputs a index key frame t ty factors term single :=
  ("single",LObj (RClass C_Expression) single) :: ("term",LObj (RClass C_Term) term) ::
  registration_at a index key frame t ty factors.
Definition select_code a index key frame t ty factors term single kind cur conversion result yes no cont ret :=
  run_statement kind cur (selector_inputs a index key frame t ty factors term single)
    (division_selection conversion result yes no) cont ret.
Local Abbreviation node_of p := (NativeCxxValue.member p F_node).
Definition prim_at term g := extend g (node_of term) (PAlt 3).

(* The same captured function has the registration, the local copy
   that survives moving key, and the later selection of define_division. *)
Lemma variable_selection_site : exists f frame check key lookup limit index emplace single insert bounds
    conversion result yes no rest,
  kernel_function 443 = Some f /\ scope_of f = division_scope /\
  fn_body f = Some (SBlock (SSeq frame (SSeq check (SSeq key (SSeq lookup (SSeq limit (SSeq index
    (SSeq (SExpr registration_expr) (SSeq term_local (SSeq emplace (SSeq single (SSeq insert (SSeq bounds
      (SSeq (division_selection conversion result yes no) rest)))))))))))))).
Proof.
  let decl := eval vm_compute in (kernel_function 443) in
  let code := match decl with Some ?f => f end in
  exists code. do 15 eexists. split; [vm_compute; reflexivity|]. split; reflexivity.
Qed.

Definition scope_stmt :=
  SDecl (TyName "detail::BuilderFuel::Scope" []) "frame" (IEq (ECall (EFunction 24) [EId "fuel_" []])).
Definition scope_check :=
  SIf false SSkip (CExpr (EUn UNot (EId "frame" [])))
    (SReturn (Some (ECall (EFunction 426) [EStr "arithmetic translation recursion limit exceeded"]))) SSkip.
Definition scope_prefix tail := SBlock (SSeq scope_stmt (SSeq scope_check tail)).
Definition guard_stmt yes no rest :=
  SSeq type_declaration (SSeq quotient_declaration
    (SSeq (SIf false SSkip (CExpr division_expression) yes no) rest)).
Definition division_method tail :=
  Func "Builder::define_division" "kernel/src/linear.cpp" true "Builder" false false false []
    [Param (TyRef (TyConst (TyName "Prim" []))) "primitive"] [None]
    (TyName "std::expected" [TyName "void" []; TyName "CoreError" []]) [] (Some (scope_prefix tail)).

Lemma division_method_site : exists yes no rest,
  kernel_function 449 = Some (division_method (guard_stmt yes no rest)).
Proof.
  let f := eval vm_compute in (kernel_function 449) in
  change (exists yes no rest, f = Some (division_method (guard_stmt yes no rest))).
  do 3 eexists. reflexivity.
Qed.

Definition division_entry a p k := Invoke 449 [RLoc (at_cell a); RLoc p] k.
Definition division_kind := ByValue (RExp RUnit (RClass C_CoreError)).
Definition bind_primitive a p tail :=
  NativeUnrLibrary.bind_reference kernel_layout (RClass C_Prim) (RLoc p)
    (fun q => NativeUnrSource.body_in kernel_names kernel_global kernel_layout kernel_tables
       NativeUnrRun.kernel_marks division_scope division_kind (scope_prefix tail)
       [("primitive",LRef (RClass C_Prim) q); ("this",LRef RAny (at_cell a))]) Return.
Lemma entry_primitive : forall a p tail, kernel_function 449 = Some (division_method tail) ->
  NativeUnrRun.kernel_enter 449 [RLoc (at_cell a);RLoc p] = bind_primitive a p tail.
Proof.
  intros a p tail Decl.
  pose proof (NativeUnrRunWithin.entered_function _ _ 0%N [RLoc (at_cell a);RLoc p] Decl) as Entry.
  cbn [NativeUnrMarks.variant] in Entry. rewrite Entry. reflexivity.
Qed.

(* The right operand of each test is a resting name or a constant.
   Both orders give the same command after consuming the actual turn.
   Check each residue independently for the captured operands. *)
Local Ltac next_command :=
  lazymatch goal with |- goes ?E ?enter ?open ?rs (Running ?cmd ?K ?s) ?z =>
    let cmd := eval hnf in cmd in change (goes E enter open rs (Running cmd K s) z)
  end.

Definition selector_clock n op :=
  match op with
  | Syntax.ORem => S (S (S (S (S n))))
  | _ => S (S (S (S n)))
  end.
Local Ltac scalar_order :=
  next_command; refine (goes_step _ _ _ _ Tick _ _ [] _ _); [intros; reflexivity|];
  cbv beta; lazymatch goal with |- goes _ _ _ _ (Running (in_any_order ?n ?us ?f ?k) _ _) _ =>
    replace (in_any_order n us f k) with (in_any_order 0 us f k)
      by (let H := fresh "Order" in
          assert (H : n mod 2 = 0 \/ n mod 2 = 1)
            by (pose proof (Nat.mod_upper_bound n 2 ltac:(discriminate)); lia);
          unfold in_any_order; cbn [map List.length NativeCxxOperands.indexed NativeCxxOperands.ordered];
          destruct H as [-> | ->]; cbn [NativeCxxOperands.taken_out];
          rewrite Nat.mod_1_r; reflexivity)
  end.
Local Ltac read_pointer ptr :=
  next_command; refine (goes_step _ _ _ _ (Action Access) _ _ [] _ _); [intros; reflexivity|];
  next_command; rewrite ptr;
  next_command; eapply goes_load;
    [unfold fetch; cbn [born memory next tick root at_cell lookup]; rewrite Nat.eqb_refl; reflexivity|reflexivity|];
  next_command; eapply goes_load;
    [unfold fetch; cbn [born memory next tick root at_cell lookup]; rewrite Nat.eqb_refl; reflexivity|reflexivity|];
  next_command; refine (goes_step _ _ _ _ (Action Access) _ _ [] _ _);
    [intros; cbn [step NativeUnrMachine.perform];
     rewrite (proj2 (NativeCxxOperands.heap_same_iff _ _) eq_refl); reflexivity|].
Local Ltac read_operation bound prim :=
  next_command; eapply goes_load;
    [cbn [born memory next tick]; rewrite NativeCxxLogic.fetch_there by exact (Nat.lt_neq _ _ bound);
      eapply NativeCxxLogic.fetch_member; [exact prim|reflexivity]
    |reflexivity|].

Lemma selected_primitive : forall E a index key frame t ty factors term single kind cur
    conversion result yes no cont ret M n K cl op w s x y factor fields,
  let c := select_code a index key frame t ty factors term single kind cur conversion result yes no cont ret in
  let p := prim_at term (generation cl) in
  lookup (root term) M = Some cl ->
  fetch M term = Some (enc_of_term (Syntax.Prim op w s [x;y])) ->
  fetch M factors = Some (VVec (RClass C_Term) [factor]) ->
  fetch M ty = Some (type_value w s) ->
  fetch M (at_cell a) = Some (VObj C_Builder fields) ->
  NativeCxxLogic.below n M ->
  (op = Syntax.OQuot \/ op = Syntax.ORem) ->
  exists k,
    let after := State ((n,Cell 0 (VPtr (Some p))) :: M) (selector_clock n op) in
    fetch (memory after) p = Some (NativeKernelLinear.enc_prim op w s [x;y]) /\
    goes E NativeUnrRun.kernel_enter NativeUnrRun.kernel_open []
      (Running c K (State M n)) (Running (division_entry a p k) (Automatic n :: K) after).
Proof.
  intros E a index key frame t ty factors term single kind cur
    conversion result yes no cont ret M n K cl op w s x y factor fields c p
    Get Term Factors Ty Builder Low Ops.
  assert (Node : fetch M (node_of term) = Some (VAlt 3 (NativeKernelLinear.enc_prim op w s [x;y]))).
  { eapply NativeCxxLogic.fetch_member; [exact Term|reflexivity]. }
  pose proof (NativeCxxLogic.fetch_extend M (node_of term) (PAlt 3) _
      (NativeKernelLinear.enc_prim op w s [x;y]) cl Get Node eq_refl) as Primitive.
  assert (Root : root p < n) by exact (Low _ _ Get).
  assert (Valid : current (node_of term) cl = true).
  { unfold fetch in Node. change (root (node_of term)) with (root term) in Node.
    rewrite Get in Node. destruct (current _ _); [reflexivity|discriminate]. }
  eexists. split.
  { cbn [memory]. rewrite NativeCxxLogic.fetch_there by lia. exact Primitive. }
  next_command. eapply goes_load; [exact Node|reflexivity|].
  next_command. eapply goes_part; [exact Get|exact Valid|].
  next_command. apply goes_begin.
  remember NativeUnrRun.kernel_marks as marks eqn:Marks.
  next_command.
  assert (Plain : NativeUnrMarks.declared_class marks division_scope "factors" = None).
  { rewrite Marks. vm_compute. reflexivity. }
  assert (Vector : NativeUnrMarks.table_here marks division_scope (EId "factors" []) = false).
  { rewrite Marks. vm_compute. reflexivity. }
  lazymatch goal with |- context [NativeUnrSource.object_class _ _ ?env ?e] =>
    change (NativeUnrSource.object_class marks division_scope env e) with
      (NativeUnrMarks.declared_class marks division_scope "factors")
  end. rewrite Plain,Vector.
  next_command. eapply goes_load;
    [cbn [born memory next]; rewrite NativeCxxLogic.fetch_there by exact
      (Nat.lt_neq _ _ (NativeCxxLogic.fetch_root _ _ _ _ Factors Low)); exact Factors|reflexivity|].
  next_command. eapply goes_load;
    [unfold fetch; cbn [born memory next root at_cell lookup]; rewrite Nat.eqb_refl; reflexivity
    |reflexivity|].
  assert (Ptr : NativeUnrMarks.iterator_here marks division_scope (EId "primitive" []) = false)
    by (rewrite Marks; vm_compute; reflexivity).
  scalar_order. read_pointer Ptr.
  next_command. eapply goes_load;
    [cbn [born memory next tick]; rewrite NativeCxxLogic.fetch_there by exact (Nat.lt_neq _ _ Root);
      exact (proj1 (primitive_parts _ _ _ _ _ _ _ Primitive))|reflexivity|].
  next_command. eapply goes_load;
    [cbn [born memory next tick]; rewrite NativeCxxLogic.fetch_there by exact
      (Nat.lt_neq _ _ (NativeCxxLogic.fetch_root _ _ _ _ Ty Low)); exact Ty|reflexivity|].
  destruct (NativeKernelValues.int_compares w (sign_number s) w (sign_number s)) as (b & B & [_ Yes]).
  specialize (Yes (conj eq_refl eq_refl)). subst b. next_command. unfold type_value. rewrite B.
  scalar_order. read_pointer Ptr. read_operation Root Primitive.
  destruct Ops as [-> | ->].
  all: scalar_order; read_pointer Ptr; read_operation Root Primitive.
  2: scalar_order; read_pointer Ptr; read_operation Root Primitive.
  all: next_command; rewrite Ptr.
  all: next_command; eapply goes_load;
    [unfold fetch; cbn [born memory next tick root at_cell lookup]; rewrite Nat.eqb_refl; reflexivity|reflexivity|].
  all: next_command; eapply goes_load;
    [unfold fetch; cbn [born memory next tick root at_cell lookup]; rewrite Nat.eqb_refl; reflexivity|reflexivity|].
  all: assert (Args : NativeUnrMarks.table_here marks division_scope
       (EArrow (EId "primitive" []) "arguments") = false) by (rewrite Marks; vm_compute; reflexivity).
  all: next_command; rewrite Args.
  all: next_command; eapply goes_load;
    [cbn [born memory next tick]; rewrite NativeCxxLogic.fetch_there by exact (Nat.lt_neq _ _ Root);
      exact (proj2 (primitive_parts _ _ _ _ _ _ _ Primitive))|reflexivity|].
  all: next_command; eapply goes_load;
    [unfold fetch; cbn [born memory next tick root at_cell lookup]; rewrite Nat.eqb_refl; reflexivity|reflexivity|].
  all: next_command; eapply goes_load;
    [unfold fetch; cbn [born memory next tick root at_cell lookup]; rewrite Nat.eqb_refl; reflexivity|reflexivity|].
  all: subst marks; next_command; eapply peek_value;
    [cbn [born memory next tick]; rewrite NativeCxxLogic.fetch_there by exact
      (Nat.lt_neq _ _ (NativeCxxLogic.fetch_root _ _ _ _ Builder Low)); exact Builder|].
  all: next_command; apply goes_here.
Qed.

Definition took_level a M (r : nat) N :=
  match r with
  | 0 => N = M
  | S d => assign false M (counter a) (V_index d) = Some N
  end.
Definition has_level r := negb (Nat.eqb r 0).

(* A primitive, even when it has a versioned place inside the same
   root, cannot be the fuel counter or contain it. *)
Lemma primitive_path : forall v r path op w s x y,
  path_get [PField F_fuel_] v = Some (enc_fuel r) ->
  path_get path v = Some (NativeKernelLinear.enc_prim op w s [x;y]) ->
  NativeKernelProjectionApart.divergent [PField F_fuel_;PField F_remaining_] path = true.
Proof.
  intros v r [|st tail] op w s x y Fuel Read.
  - injection Read as ->. discriminate Fuel.
  - cbn [NativeKernelProjectionApart.divergent].
    destruct (NativeCxxOperands.step_same (PField F_fuel_) st) eqn:Step; [|reflexivity].
    apply NativeCxxOperands.step_same_iff in Step. subst st.
    cbn [path_get] in Fuel, Read. destruct (step_get _ v); [|discriminate].
    injection Fuel as ->. destruct tail as [|[f| | | | | | |] rest]; try discriminate.
    cbn [enc_fuel path_get step_get field_get] in Read.
    destruct (Pos.eqb f F_remaining_); [|discriminate].
    destruct rest as [|st rest]; [discriminate|]. destruct st; discriminate.
Qed.

Lemma level_primitive : forall M N a r p op w s x y,
  fetch M (fuel_place a) = Some (enc_fuel r) ->
  took_level a M r N ->
  fetch M p = Some (NativeKernelLinear.enc_prim op w s [x;y]) ->
  fetch N p = Some (NativeKernelLinear.enc_prim op w s [x;y]).
Proof.
  intros M N a [|r] p op w s x y Fuel Put Read.
  - now rewrite (Put : N = M).
  - cbn [took_level] in Put. destruct (Nat.eq_dec (root p) a) as [Root|Away].
    2: { unfold fetch in Read |- *. rewrite (NativeCxxHeapLogic.assign_other _ _ _ _ _ Put Away).
         exact Read. }
    unfold assign in Put. unfold fetch in Read, Fuel |- *.
    rewrite Root in Read |- *. change (root (counter a)) with a in Put.
    change (root (fuel_place a)) with a in Fuel.
    destruct (lookup a M) as [cl|] eqn:Here; [|discriminate].
    change (path_get [PField F_fuel_] (contents cl) = Some (enc_fuel (S r))) in Fuel.
    destruct (current p cl) eqn:Valid; [|discriminate].
    pose proof (primitive_path _ _ _ _ _ _ _ _ Fuel Read) as Separate.
    destruct (path_set _ _ _) as [v|] eqn:SetAt; [|discriminate].
    injection Put as <-. rewrite (NativeCxxHeapLogic.lookup_update_same _ _ _ _ Here).
    change ((if current p cl then path_get (NativeCxxValue.path p) v else None) =
      Some (NativeKernelLinear.enc_prim op w s [x;y])).
    rewrite Valid, (NativeKernelProjectionApart.path_write_frame _ _ _ _ SetAt _ Separate). exact Read.
Qed.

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

(* The Scope constructor yields a disabled scope for level zero.
   On positive levels the only persistent change is a decrement. *)
Lemma checked_scope : forall a M n r N k K last F u,
  a < n -> (Z.of_nat r < 4294967296)%Z -> fetch M (fuel_place a) = Some (enc_fuel r) ->
  took_level a M r N ->
  paired (k (RVal (pushed_frame (fuel_place a) (has_level r)))) K (State N (S n)) last F u ->
  paired (Invoke 24 [RLoc (fuel_place a)] k) K (State M n) last F u.
Proof.
  intros a M n r N k K last F u Low Bound Read Store Tail.
  pose proof (NativeCxxLogic.fetch_member _ _ F_remaining_ _ (V_index r) Read eq_refl) as Dec.
  control_step. body_at 24%positive [RLoc (fuel_place a)]. control_step.
  head_command. apply paired_begin.
  head_command. eapply paired_peek;
    [cbn [born memory]; rewrite NativeCxxLogic.fetch_there by exact (Nat.lt_neq _ _ Low); exact Read
    |intros; discriminate|].
  head_command. eapply paired_write;
    [reflexivity|cbn [born memory next]; eapply NativeCxxLogic.assign_here; reflexivity|].
  head_command. eapply paired_load;
    [cbn [born memory next]; rewrite NativeCxxLogic.fetch_there by exact (Nat.lt_neq _ _ Low); exact Dec
    |reflexivity|intros; discriminate|].
  assert (Range : NativeCxxInteger.in_kind (KU 32) (Z.of_nat r) = true).
  { apply NativeCxxLogic.in_range. change (0 <= Z.of_nat r <= 4294967295)%Z. lia. }
  head_command. change (if (32 <=? 32)%Z then KU 32 else KI 32) with (KU 32).
  rewrite (NativeCxxInteger.convert_in_kind _ _ Range).
  head_command. eapply paired_write;
    [reflexivity|cbn [born memory next]; eapply NativeCxxLogic.assign_here; reflexivity|].
  head_command. eapply paired_load;
    [unfold fetch; cbn [born memory next root at_cell member lookup]; rewrite Nat.eqb_refl; reflexivity
    |reflexivity|intros; discriminate|].
  destruct r as [|r].
  - cbn [took_level] in Store. subst N.
    head_command. eapply paired_peek;
      [unfold fetch; cbn [born memory next root at_cell member lookup]; rewrite Nat.eqb_refl; reflexivity
      |intros; discriminate|].
    head_command. cbn [born memory next]. apply paired_leave.
    control_step. control_step. exact Tail.
  - head_command. eapply paired_peek;
      [unfold fetch; cbn [born memory next root at_cell member lookup]; rewrite Nat.eqb_refl; reflexivity
      |intros; discriminate|].
    head_command. eapply paired_load;
      [cbn [born memory next]; rewrite NativeCxxLogic.fetch_there by exact (Nat.lt_neq _ _ Low); exact Dec
      |reflexivity|intros; discriminate|].
    head_command. eapply paired_peek;
      [cbn [born memory next]; rewrite NativeCxxLogic.fetch_there by exact (Nat.lt_neq _ _ Low); exact Dec
      |intros; discriminate|].
    head_command. change (if (32 <=? 32)%Z then KU 32 else KI 32) with (KU 32).
    rewrite (NativeCxxInteger.convert_in_kind _ _ Range).
    change (NativeCxxInteger.convert (KU 32) 1) with 1%Z.
    rewrite Nat2Z.inj_succ, Z.sub_1_r, Z.pred_succ.
    assert (Range' : NativeCxxInteger.in_kind (KU 32) (Z.of_nat r) = true).
    { apply NativeCxxLogic.in_range. change (0 <= Z.of_nat r <= 4294967295)%Z. lia. }
    rewrite Range'. cbn [is_scalar].
    rewrite (NativeCxxInteger.convert_in_kind _ _ Range').
    eapply paired_write; [reflexivity
      |cbn [born memory next]; apply NativeCxxLogic.assign_there; [exact (Nat.lt_neq _ _ Low)|exact Store]|].
    head_command. eapply paired_peek;
      [unfold fetch; cbn [born memory next root at_cell member lookup]; rewrite Nat.eqb_refl; reflexivity
      |intros; discriminate|].
    head_command. cbn [born memory next]. apply paired_leave.
    control_step. control_step. rewrite <- Nat2Z.inj_succ. exact Tail.
Qed.

Definition frame_at a N n entered := born (pushed_frame (fuel_place a) entered) (State N (S n)).
Definition guard_branch yes no rest :=
  remaining division_kind None yes no rest (fun _ => done CNext).
Definition division_stack n k K :=
  Destructor (Invoke 25 [RLoc (at_cell (S n))] (fun _ => Cleaned)) :: Automatic (S n) :: Caller k :: K.
Definition close_scope n (k : unit -> command) :=
  Invoke 25 [RLoc (at_cell (S n))] (fun _ => k tt).
Definition exit_scope n c :=
  Leave (quiet (close_scope n) (fun _ =>
    Leave (then_ (done c) (done CNext) (fun u => NativeUnrSource.returned division_kind u Return)))).
Definition live_guard a p n yes no rest :=
  guard_code a p (at_cell (S n)) (RClass 9%positive) division_kind None (guard_branch yes no rest) (exit_scope n).

Definition exhausted := "arithmetic translation recursion limit exceeded".
Definition report_limit fail :=
  Acquire [Text (String.length exhausted)] (Invoke 426 [RVal (VStr exhausted)] fail).

Lemma opens_division_exact : forall a M n r N p k K op w s x y,
  a < n -> (Z.of_nat r < 4294967296)%Z -> fetch M (fuel_place a) = Some (enc_fuel r) ->
  took_level a M r N ->
  fetch M p = Some (NativeKernelLinear.enc_prim op w s [x;y]) ->
  forall yes no rest, kernel_function 449 = Some (division_method (guard_stmt yes no rest)) ->
  exists cmd,
    paired (division_entry a p k) K (State M n)
      cmd (division_stack n k K) (frame_at a N n (has_level r)) /\
    match r with
    | 0 => exists fail, cmd = report_limit fail /\
        forall fields, let err := VObj C_CoreError fields in
        fail (RVal (VUnexpected err)) = exit_scope n (CReturn (RVal (VExp RUnit (RClass C_CoreError) false err)))
    | S _ => cmd = live_guard a p n yes no rest
    end.
Proof.
  intros a M n r N p k K op w s x y Low Bound Read Store Prim yes no rest Decl.
  eexists. split.
  unfold division_entry. control_step. rewrite (entry_primitive _ _ _ Decl).
  head_command. eapply paired_peek; [exact Prim|intros; discriminate|].
  head_command. eapply paired_peek; [exact Read|intros; discriminate|].
  head_command. refine (checked_scope a M n r N _ _ _ _ _ Low Bound Read Store _).
  head_command. apply paired_begin.
  control_step.
  head_command. eapply paired_load;
    [unfold fetch; cbn [born memory next root at_cell member lookup]; rewrite Nat.eqb_refl; reflexivity
    |reflexivity|intros; discriminate|].
  head_command. cbn [born memory next]. control_step.
  body_at 28%positive [RLoc (at_cell (S n))]. control_step.
  head_command. eapply paired_load;
    [unfold fetch; cbn [born memory next root at_cell member lookup]; rewrite Nat.eqb_refl; reflexivity
    |reflexivity|intros; discriminate|].
  control_step. control_step.
  apply paired_rest.
  destruct r as [|r]; [|reflexivity].
  eexists. split. unfold report_limit.
  lazymatch goal with |- ?x = ?y => let c := eval hnf in x in change (c = y) end.
  f_equal. lazymatch goal with |- ?x = ?y => let c := eval hnf in x in change (c = y) end.
  reflexivity.
  intros. reflexivity.
Qed.

Corollary opens_division : forall a M n r N p k K op w s x y,
  a < n -> (Z.of_nat r < 4294967296)%Z -> fetch M (fuel_place a) = Some (enc_fuel r) ->
  took_level a M r N ->
  fetch M p = Some (NativeKernelLinear.enc_prim op w s [x;y]) ->
  forall yes no rest, kernel_function 449 = Some (division_method (guard_stmt yes no rest)) ->
  exists cmd,
    paired (division_entry a p k) K (State M n)
      cmd (division_stack n k K) (frame_at a N n (has_level r)) /\
    match r with
    | 0 => exists fail, cmd = report_limit fail
    | S _ => cmd = live_guard a p n yes no rest
    end.
Proof.
  intros * Low Bound Read Store Prim yes no rest Decl.
  destruct (opens_division_exact a M n r N p k K op w s x y Low Bound Read Store Prim yes no rest Decl)
    as (cmd & Run & Case).
  exists cmd. split; [exact Run|]. destruct r; [|exact Case].
  destruct Case as (fail & Code & _). now exists fail.
Qed.

Lemma level_frame : forall M N a r tree g n pending,
  a < n -> took_level a M r N ->
  map_at T_divisions (rows tree) g (State M n) (divisions_field a) ->
  registered a tree M pending ->
  map_at T_divisions (rows tree) g (frame_at a N n (has_level r)) (divisions_field a) /\
  registered a tree (memory (frame_at a N n (has_level r))) pending.
Proof.
  intros M N a r t g n pending Low Put Map Before.
  assert (Kept : map_at T_divisions (rows t) g (State N n) (divisions_field a)).
  { destruct r as [|r]; [now rewrite (Put : N = M)|].
    destruct Map as (v & Here & V & At).
    change (lookup a M = Some (Cell g v)) in Here.
    cbn [took_level] in Put. unfold assign in Put.
    change (root (counter a)) with a in Put. rewrite Here in Put.
    destruct (path_set _ _ _) as [v'|] eqn:SetAt; [|discriminate].
    injection Put as <-. exists v'. split.
    - exact (NativeCxxHeapLogic.lookup_update_same _ _ _ _ Here).
    - split; [exact V|].
      rewrite (NativeKernelProjectionApart.path_write_frame _ _ _ _ SetAt
        (NativeCxxValue.path (divisions_field a)) eq_refl). exact At. }
  split.
  - eapply fresh_map with (n := n); [change (a <> S n)|exact Kept].
    lia.
  - cbn [frame_at born memory next]. apply registered_fresh; [lia|].
    destruct r as [|r]; [now rewrite (Put : N = M)|].
    cbn [took_level] in Put.
    destruct (registered_dec a t N pending) as [Count|Lost]; [exact Count|].
    destruct (registration_write _ _ _ _ _ _ _ _ Before Put eq_refl Lost)
      as [Bad|[Bad|Bad]]; discriminate.
Qed.

Definition division_use i origin pre base sigma own h M n K a p k r w s x y
    cq A B method j gq tree dt g pending :=
  let area := Site (divisions_field a) cq A B method j in
  let enter := division_entry a p k in
  let initial := at_host i sigma own h enter K in
  let F := division_stack n k K in
  exists N cmd es saved,
    let after := frame_at a N n (has_level r) in
    let final := at_host i sigma own saved cmd F in
    let target := (sigma,Running cmd F after) in
    let trace := pre ++ es in
    took_level a M r N /\ requests es = [] /\ host_walk initial es final /\
    through_call i origin (table_reply i base) trace target /\
    client_at i final target /\ linked area saved gq tree dt g /\
    registered a tree (memory after) (S pending) /\
    match r with
    | 0 => exists fail, cmd = report_limit fail
    | S _ => exists yes no rest,
        kernel_function 449 = Some (division_method (guard_stmt yes no rest)) /\
        cmd = live_guard a p n yes no rest /\
        division_after i origin trace base sigma own saved (memory after) (next after) F
          a p (at_cell (S n)) (RClass 9%positive) division_kind None (guard_branch yes no rest)
          (exit_scope n) w s x y cq A B method j gq tree dt g pending
    end.

Lemma use_registration : forall i origin pre base sigma own h M n K a p k r op w s x y
    cq A B method j gq tree dt g pending,
  let area := Site (divisions_field a) cq A B method j in
  let enter := division_entry a p k in
  let initial := at_host i sigma own h enter K in
  let start := (sigma,Running enter K (State M n)) in
  source i (table_reply i base) origin pre start -> client_at i initial start ->
  linked area h gq tree dt g -> registered a tree M (S pending) ->
  fetch M (fuel_place a) = Some (enc_fuel r) -> (Z.of_nat r < 4294967296)%Z ->
  fetch M p = Some (NativeKernelLinear.enc_prim op w s [x;y]) ->
  Syntax.int_ty_ok w s = true -> NativeKernelTrees.term_fits x -> NativeKernelTrees.term_fits y ->
  division_use i origin pre base sigma own h M n K a p k r w s x y cq A B method j gq tree dt g pending.
Proof.
  intros i origin pre base sigma own h M n K a p k r op w s x y cq A B method j gq tree dt g pending
    area enter initial start Steps Client Link Count Read Bound Prim OK X Y.
  pose proof (running_below _ _ _ _ _ _ _ _ Client) as Low.
  assert (Below : a < n) by exact (NativeCxxLogic.fetch_root _ _ _ _ Read Low).
  assert (Cell : root p < n) by exact (NativeCxxLogic.fetch_root _ _ _ _ Prim Low).
  assert (Charge : exists N, took_level a M r N).
  { destruct r as [|r]; [exists M; reflexivity|].
    eapply NativeKernelLinearRanges.assign_fetched with (v := V_index (S r)).
    - repeat constructor.
    - eapply NativeCxxLogic.fetch_member; [exact Read|reflexivity]. }
  destruct Charge as [N Put].
  destruct division_method_site as (yes & no & rest & Decl).
  destruct (opens_division a M n r N p k K op w s x y Below Bound Read Put Prim yes no rest Decl)
    as (cmd & Open & What).
  destruct (Open i sigma own h Client) as (es & saved & Free & Walk & Course & After).
  pose proof (projected_view i sigma (fun _ => enter) K own h M n (Normal (RVal VUnit)) Client) as View.
  assert (Tidy : NativeUnrBufferHost.tidy (actual i) own h)
    by (destruct Client as ([_ Seen] & _); inversion Seen; assumption).
  pose proof (linked_view _ _ _ _ _ _ _ _ _ Link Tidy View) as Map.
  destruct (level_frame _ _ _ _ _ _ _ _ Below Put Map Count) as [Kept Fresh].
  set (next_state := frame_at a N n (has_level r)).
  pose proof (running_link i area _ _ _ _ _ _ _ _ _ _ (memory next_state) (next next_state)
    Link After Kept) as Here.
  assert (Reach : source i (table_reply i base) origin (pre ++ es)
    (sigma,Running cmd (division_stack n k K) next_state)).
  { eapply course_app; [exact Steps|exact (Course _)]. }
  exists N,cmd,es,saved. split; [exact Put|]. split; [exact Free|]. split; [exact Walk|]. split.
  { apply keep_course; [exact Reach|intros [Bad|Bad]; discriminate]. }
  split; [exact After|]. split; [exact Here|]. split; [exact Fresh|].
  assert (Still : fetch (memory next_state) p = Some (NativeKernelLinear.enc_prim op w s [x;y])).
  { cbn [next_state frame_at born memory next]. rewrite NativeCxxLogic.fetch_there by lia.
    exact (level_primitive _ _ _ _ _ _ _ _ _ _ Read Put Prim). }
  destruct r; [exact What|]. subst cmd. exists yes,no,rest. split; [exact Decl|]. split; [reflexivity|].
  eapply division_after_guard; [exact Reach|exact After|exact Here|exact Fresh|exact Still|exact OK|exact X|exact Y].
Qed.

Lemma registered_key : forall M N a b v,
  assign true M (variables_at a) v = Some N ->
  fetch N (NativeCxxValue.member (at_cell b) F_term) =
  fetch M (NativeCxxValue.member (at_cell b) F_term).
Proof.
  intros * Put. unfold assign in Put. change (root (variables_at a)) with a in Put.
  destruct (lookup a M) as [cl|] eqn:Here; [|discriminate].
  destruct (path_set _ _ _) as [after|] eqn:SetAt; [|discriminate]. injection Put as <-.
  unfold fetch. change (root (NativeCxxValue.member (at_cell b) F_term)) with b.
  destruct (Nat.eq_dec b a) as [->|Other].
  - rewrite (NativeCxxHeapLogic.lookup_update_same _ _ _ _ Here), Here.
    exact (NativeKernelProjectionApart.path_write_frame _ _ _ _ SetAt [PField F_term] eq_refl).
  - now rewrite (NativeCxxHeapLogic.lookup_update_other _ _ _ _ Other).
Qed.

Definition after_register a index key frame t ty factors kind cur cont ret :=
  run_statement kind cur (registration_at a index key frame t ty factors) term_local cont ret.
Definition term_live a index key frame t ty factors (cont : links -> prog control) ret q :=
  cont (("term",LObj (RClass C_Term) q) :: registration_at a index key frame t ty factors)
    (fun c : control => Leave (ret c)).

Lemma copying_term : forall a index key frame t ty factors kind cur cont ret op w s x y,
  let z := Syntax.Prim op w s [x;y] in
  NativeKernelTrees.term_fits z ->
  exists h, after_register a index key frame t ty factors kind cur cont ret =
    Load (NativeCxxValue.member key F_term) h /\
    h (enc_of_term z) = Acquire (term_cost z) (Begin (enc_of_term z)
      (term_live a index key frame t ty factors cont ret)).
Proof.
  intros * Fit. eexists. split.
  - lazymatch goal with |- ?x = ?y => let c := eval hnf in x in change (c = y) end. reflexivity.
  - unfold z in *. cbv beta. unfold copy at 1. rewrite (NativeKernelTrees.tree_copies _ Fit). reflexivity.
Qed.

(* No end or update of the local Term is needed as an assumption.
   Record the exact intervening event if its contents have been lost. *)
Definition term_changed events a v H :=
  fetch H (at_cell a) <> Some v /\
  (In (EndCell a) events \/ exists flag loc w, In (ChangeCell flag loc w) events /\ root loc = a).

Lemma local_term : forall i pi sigma c K M b v es tau f L H d,
  let start := (sigma,Running c K (born v (State M b))) in
  let stop := (tau,Running f L (State H d)) in
  source i pi start es stop ->
  term_changed es b v H \/ fetch H (at_cell b) = Some v.
Proof.
  intros i pi sigma c K M b v es tau f L H d start stop Path.
  assert (Fate : Forall (NativeUnrBufferEvidence.spares b) es \/
     In (EndCell b) es \/ exists flag loc w, In (ChangeCell flag loc w) es /\ root loc = b).
  { clear Path. induction es as [|e es [Good|[End|(flag & loc & w & In & Root)]]].
    - left. constructor.
    - destruct e as [| |addr|flag loc w| | | | |]; try solve [left; constructor; [exact I|exact Good]].
      + destruct (Nat.eq_dec b addr) as [->|Other]; [right; left; now left|].
        left. constructor; assumption.
      + destruct (Nat.eq_dec b (root loc)) as [Same|Other].
        * right. right. exists flag,loc,w. split; [now left|exact (eq_sym Same)].
        * left. constructor; assumption.
    - right. left. now right.
    - right. right. exists flag,loc,w. split; [now right|exact Root]. }
  destruct Fate as [Free|Touched].
  - pose proof (NativeUnrBufferEvidence.cell_course _ _ _ _ _ Path b (memory (born v (State M b)))
      eq_refl (Nat.lt_succ_diag_r b) Free) as Equal.
    change (lookup b H = lookup b ((b,Cell 0 v) :: M)) in Equal.
    right. unfold fetch. cbn [root at_cell]. rewrite Equal. cbn [lookup]. now rewrite Nat.eqb_refl.
  - destruct (fetch H (at_cell b)) as [u|] eqn:Look.
    + destruct (NativeCxxOperands.value_same u v) eqn:Test.
      * apply NativeCxxOperands.value_same_iff in Test. now right; subst.
      * left. split; [|exact Touched]. rewrite Look. intro Eq. injection Eq as E.
        apply NativeCxxOperands.value_same_iff in E. congruence.
    + left. split; [now rewrite Look|exact Touched].
Qed.

(* The body between the two native statements is an arbitrary
   marked course. At the call the only new cell is the local pointer,
   and its target is the selected alternative of the same copied term. *)
Definition variable_input i origin pre base sigma M b cmd K a op w s x y cq A B method j gq tree dt pending :=
  let v := enc_of_term (Syntax.Prim op w s [x;y]) in
  let start := (sigma,Running cmd K (born v (State M b))) in
  forall gap tau H d L index key frame t ty factors single kind cur conversion result yes no cont ret
    fields factor fuel,
  let c := select_code a index key frame t ty factors (at_cell b) single kind cur conversion result yes no cont ret in
  let selecting := (tau,Running c L (State H d)) in
  source i (table_reply i base) start gap selecting ->
  fetch H factors = Some (VVec (RClass C_Term) [factor]) ->
  fetch H ty = Some (type_value w s) ->
  fetch H (at_cell a) = Some (VObj C_Builder fields) ->
  fetch H (fuel_place a) = Some (enc_fuel fuel) -> (Z.of_nat fuel < 4294967296)%Z ->
  (term_changed gap b v H /\
   (In (EndCell b) gap -> forall pi, source i pi selecting [Fault Access] (tau,Stopped Undefined))) \/
  exists cl k es rho,
    let p := prim_at (at_cell b) (generation cl) in
    let N := (d,Cell 0 (VPtr (Some p))) :: H in
    let n := selector_clock d op in
    let F := Automatic d :: L in
    let call := division_entry a p k in
    let entry := (rho,Running call F (State N n)) in
    let run := gap ++ es in
    lookup b H = Some cl /\ fetch N p = Some (NativeKernelLinear.enc_prim op w s [x;y]) /\
    requests es = [] /\ source i (table_reply i base) selecting es entry /\
    through_call i origin (table_reply i base) (pre ++ run) entry /\
    forall own h, client_at i (at_host i rho own h call F) entry ->
    (fetch H (divisions_field a) <> Some (map_value T_divisions (rows tree)) /\
      NativeUnrTableStable.damaging i (table_reply i base) start run entry
        T_divisions (rows tree) (divisions_field a)) \/
    (~registered a tree H (S pending) /\
      interrupts i (table_reply i base) start run entry a tree (S pending)) \/
    exists g, division_use i origin (pre ++ run) base rho own h N n F a p k fuel w s x y
      cq A B method j gq tree dt g pending.

Lemma selected_input : forall i origin pre base sigma own saved M b cmd K a op w s x y
    cq A B method j gq tree dt g pending,
  let v := enc_of_term (Syntax.Prim op w s [x;y]) in
  let area := Site (divisions_field a) cq A B method j in
  let start := (sigma,Running cmd K (born v (State M b))) in
  owed i -> source i (table_reply i base) origin pre start ->
  client_at i (at_host i sigma own saved cmd K) start ->
  linked area saved gq tree dt g ->
  registered a tree (memory (born v (State M b))) (S pending) ->
  Syntax.int_ty_ok w s = true -> NativeKernelTrees.term_fits x -> NativeKernelTrees.term_fits y ->
  (op = Syntax.OQuot \/ op = Syntax.ORem) ->
  variable_input i origin pre base sigma M b cmd K a op w s x y cq A B method j gq tree dt pending.
Proof.
  intros i origin pre base sigma own saved M b cmd K a op w s x y cq A B method j gq tree dt g pending
    v area start Ow Prior Client Link Count OK X Y Ops.
  unfold variable_input.
  intros gap tau H d L index key frame t ty factors single kind cur conversion result yes no cont ret
    fields factor fuel Path Factors Ty Builder Fuel Bound.
  pose proof Client as (_ & (G & Lead & _) & _).
  destruct (local_term _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path) as [Lost|Read]; [|right].
  { left. split; [exact Lost|]. intros End pi.
    destruct (NativeUnrTableStable.retired_along _ _ _ _ _ Path _ b Ow Lead (or_introl End)) as [_ Gone].
    assert (Missing : fetch H (node_of (at_cell b)) = None).
    { unfold fetch. change (root (node_of (at_cell b))) with b.
      destruct (lookup b H) eqn:Look; [|reflexivity].
      exfalso. apply Gone. exact (in_map fst _ _ (NativeUnrBufferAgreement.lookup_in _ _ _ Look)). }
    lazymatch goal with |- source _ _ (_,Running ?code _ _) _ _ =>
      let c := eval hnf in code in change code with c
    end.
    econstructor; [|constructor]. unfold on, stepping, pace.
    cbn [snd fst step NativeUnrMachine.perform memory]. now rewrite Missing. }
  assert (Cell : exists cl, lookup b H = Some cl).
  { unfold fetch in Read. cbn [root at_cell] in Read. destruct (lookup b H); [eauto|discriminate]. }
  destruct Cell as [cl Get].
  destruct (NativeUnrBufferEvidence.course_led _ _ _ _ _ Path _ Lead) as [U Visit].
  destruct (NativeUnrBufferClosures.frames_along _ _ _ Ow Visit) as [J [[_ [_ [Small _]]] _]].
  assert (Low : NativeCxxLogic.below d H).
  { intros addr cell At. exact (Small addr (in_map fst _ _ (NativeUnrBufferAgreement.lookup_in _ _ _ At))). }
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Builder Low) as Below.
  change (a < d) in Below.
  destruct (selected_primitive (replying (environment i) (table_reply i base))
    a index key frame t ty factors (at_cell b) single kind cur conversion result yes no cont ret
    H d L cl op w s x y factor fields Get Read Factors Ty Builder Low Ops) as (k & Prim & Steps).
  destruct (leads_course i _ _ _ _ Steps tau) as (es & rho & Goes & NonePaid).
  exists cl,k,es,rho. split; [exact Get|]. split; [exact Prim|]. split; [exact NonePaid|]. split; [exact Goes|].
  pose proof (course_app _ _ _ _ _ _ _ _ _ _ _ Path Goes) as Whole.
  pose proof (course_app _ _ _ _ _ _ _ _ _ _ _ Prior Whole) as Reach.
  split; [apply keep_course; [exact Reach|intros [Bad|Bad]; discriminate]|].
  intros held entry At.
  set (p := prim_at (at_cell b) (generation cl)).
  set (N := (d,Cell 0 (VPtr (Some p))) :: H).
  set (next_state := born v (State M b)).
  assert (ReadFuel : fetch N (fuel_place a) = Some (enc_fuel fuel)).
  { unfold N. rewrite NativeCxxLogic.fetch_there by exact (Nat.lt_neq _ _ Below). exact Fuel. }
  destruct (registration_across i _ sigma own saved (fun _ => cmd) K
    (memory next_state) (next next_state) (Normal (RVal VUnit)) (gap ++ es)
    rho held entry (division_entry a p k) (Automatic d :: L) N (selector_clock d op)
    a cq A B method j gq tree dt g (S pending) Client Link Count Whole At)
    as [[End|[[Diff Damage]|[Diff Loss]]]|[Current [g' Here]]].
  - destruct (NativeUnrTableStable.retired_along _ _ _ _ _ Whole _ a Ow Lead (or_introl End)) as [_ Gone].
    exfalso. apply Gone. unfold fetch in ReadFuel. change (root (fuel_place a)) with a in ReadFuel.
    destruct (lookup a N) eqn:Look; [|discriminate].
    exact (in_map fst _ _ (NativeUnrBufferAgreement.lookup_in _ _ _ Look)).
  - left. split; [|exact Damage]. unfold N in Diff.
    now rewrite NativeCxxLogic.fetch_there in Diff by exact (Nat.lt_neq _ _ Below).
  - right. left. split; [|exact Loss]. intro Had. apply Diff. now apply registered_fresh.
  - right. right. exists g'.
    exact (use_registration i origin _ base rho held entry N _ _ a p k fuel op w s x y
      cq A B method j gq tree dt g' pending Reach At Here Current ReadFuel Bound Prim OK X Y).
Qed.

(* Consume the registration_flow returned by register_division and
   first_registration. The continuation of the append is the actual
   declaration of term. Keep both refusals at the registration and
   the independent refusal while copying the local. *)
Theorem registration_input : forall i origin pre base sigma own h M n K a index addr frame t ty factors
    kind cur cont ret xs w s op x y cq A B method j gq tree dt pending,
  let key := at_cell addr in
  let k := fun _ : rv => after_register a index key frame t ty factors kind cur cont ret in
  let area := Site (divisions_field a) cq A B method j in
  let u := Syntax.Prim op w s [x;y] in
  let v := enc_of_term u in
  let live := term_live a index key frame t ty factors cont ret in
  let initial := at_host i sigma own h (register_code a index key frame t ty factors k) K in
  owed i ->
  registration_flow i origin pre base sigma own h M n K a index key frame t ty factors k
    xs w s op x y cq A B method j gq tree dt pending ->
  fetch M (NativeCxxValue.member key F_term) = Some v ->
  Syntax.int_ty_ok w s = true -> NativeKernelTrees.term_fits x -> NativeKernelTrees.term_fits y ->
  (op = Syntax.OQuot \/ op = Syntax.ORem) ->
  let '(f,r,qs) := registration_result i n xs u in
  exists es N entry g,
    let start := (sigma,ends k K (State N f) r) in
    let at_copy := response_point (actual i) sigma own entry k K r 0 in
    requests es = qs /\ host_walk initial es at_copy /\
    through_call i origin (table_reply i base) (pre ++ es) start /\
    client_at i at_copy start /\ linked area entry gq tree dt g /\
    match r with
    | Thrown e => N = M /\ caused (actual i) es e /\ registered a tree N pending
    | Normal _ =>
        let cost := term_cost u in
        let r' := granted i f cost in
        let f' := S f in
        let resume := fun _ : rv => Begin v live in
        let dst := (sigma,ends resume K (State N f') r') in
        exists fs saved,
          let final := response_point (actual i) sigma own saved resume K r' 0 in
          let trace := (pre ++ es) ++ fs in
          requests fs = [(f,0,cost)] /\ host_walk at_copy fs final /\
          through_call i origin (table_reply i base) trace dst /\
          client_at i final dst /\ linked area saved gq tree dt g /\ registered a tree N (S pending) /\
          match r' with
          | Thrown e => caused (actual i) fs e
          | Normal _ =>
              let call := live (at_cell f') in
              let F := Automatic f' :: K in
              let after := born v (State N f') in
              let seen := at_host i sigma own (NativeUnrBufferClient.declared v saved) call F in
              let target := (sigma,Running call F after) in
              let before := trace ++ [BeginCell v] in
              host_walk initial (es ++ fs ++ [BeginCell v]) seen /\
              through_call i origin (table_reply i base) before target /\ client_at i seen target /\
              variable_input i origin before base sigma N f' call F a op w s x y
                cq A B method j gq tree dt pending
          end
    end.
Proof.
  intros i origin pre base sigma own h M n K a index addr frame t ty factors kind cur cont ret
    xs w s op x y cq A B method j gq tree dt pending key k area u v live initial
    Ow Flow Read OK X Y Ops.
  unfold registration_flow in Flow. fold u in Flow.
  destruct (registration_result i n xs u) as [[f r] qs].
  destruct Flow as (es & N & entry & g & Paid & Run & Through & At & Link & Kept).
  exists es,N,entry,g. split; [exact Paid|]. split; [exact Run|]. split; [exact Through|].
  split; [exact At|]. split; [exact Link|]. destruct r as [val|err]; [|exact Kept].
  destruct Kept as (Put & Fresh & _).
  assert (Term : fetch N (NativeCxxValue.member key F_term) = Some v).
  { unfold key. rewrite (registered_key _ _ _ addr _ Put). exact Read. }
  destruct (copying_term a index key frame t ty factors kind cur cont ret op w s x y
    (proj2 (quotient_fits _ _ _ _ OK X Y))) as (get & LoadTerm & Copy).
  assert (Initial : paired (k val) K (State N f) (Acquire (term_cost u) (Begin v live)) K (State N f)).
  { unfold k. rewrite LoadTerm. eapply paired_load; [exact Term|reflexivity|intros; discriminate|].
    unfold v, u. rewrite Copy. apply paired_rest. }
  intros cost answer f' resume dst.
  destruct (Initial i sigma own entry At) as (fs & saved & Quiet & Prefix & Sources & First).
  pose proof (projected_view _ _ _ _ _ _ _ _ _ At) as View.
  assert (Tidy : NativeUnrBufferHost.tidy (actual i) own entry).
  { destruct At as ([_ Seen] & _). cbn [response_point ends snd turn_number done] in Seen.
    inversion Seen. assumption. }
  pose proof (linked_view _ _ _ _ _ _ _ _ _ Link Tidy View) as Map.
  pose proof (running_link _ _ _ _ _ _ _ _ _ _ _ _ _ _ Link First Map) as Same.
  destruct (paying_copy _ _ _ _ _ _ _ _ _ First) as (Asked & Source & Ready).
  set (event := RequestAt f 0 cost).
  set (trace := (pre ++ es) ++ fs ++ [event]).
  assert (ToCopy : source i (table_reply i base) origin trace dst).
  { eapply course_app; [exact (proj1 Through)|]. eapply course_app; [exact (Sources _)|].
    econstructor; [exact (Source _)|constructor]. }
  exists (fs ++ [event]),(ticked saved). split.
  { unfold requests in *. rewrite flat_map_app, Quiet. reflexivity. }
  split; [exact (walk_last _ _ _ Prefix _ _ Asked)|]. split.
  { apply keep_course; [exact ToCopy|unfold dst; destruct answer; intros [Bad|Bad]; discriminate]. }
  split; [exact Ready|]. split; [exact Same|]. split; [exact Fresh|].
  unfold dst, answer, granted, resume, cost, f' in *.
  destruct (serve _ f _ _) as [err|] eqn:Serve.
  - exists f,0,(term_cost u). split; [apply in_or_app; right; left; reflexivity|exact Serve].
  - destruct (declares_cell i sigma own (ticked saved) v live K N (S f) Ready)
      as (Step & BeginStep & Seen).
    set (after := born v (State N (S f))).
    assert (Reached : source i (table_reply i base) origin (trace ++ [BeginCell v])
      (sigma,Running (live (at_cell (S f))) (Automatic (S f) :: K) after)).
    { eapply course_app; [exact ToCopy|]. econstructor; [exact (BeginStep _)|constructor]. }
    assert (Low : a < f).
    { destruct Fresh as (vs & Vars & _).
      exact (NativeCxxLogic.fetch_root _ _ _ _ Vars (running_below _ _ _ _ _ _ _ _ First)). }
    assert (Next : map_at T_divisions (rows tree) g after (divisions_field a)).
    { unfold after. eapply fresh_map with (n := f); [change (a <> S f); lia|exact Map]. }
    pose proof (running_link i area _ _ _ _ _ _ _ _ _ _ (memory after) (next after)
      Link Seen Next) as Later.
    split.
    + eapply walks_together; [exact Run|]. eapply walks_together;
        [exact (walk_last _ _ _ Prefix _ _ Asked)|econstructor; [exact Step|constructor]].
    + split; [apply keep_course; [exact Reached|intros [Bad|Bad]; discriminate]|].
      split; [exact Seen|].
      eapply selected_input; [exact Ow|exact Reached|exact Seen|exact Later| |exact OK|exact X|exact Y|exact Ops].
      cbn [born memory next]. apply registered_fresh; [lia|exact Fresh].
Qed.
