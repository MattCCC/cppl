(* Builder::define_division builds a TypedTerm for divisions_.try_emplace.
   Follow both potentially throwing copies from the declarations to
   the table call in the marked program and on the physical host. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxSemantics
  NativeCxxValue NativeCxxPlatform NativeCxxMachine NativeKernelProgram NativeKernelObjects
  NativeKernelEncoding NativeKernelLinearState NativeKernelOrderedTable NativeKernelSourceDispatch
  NativeUnrTarget NativeUnrMachine NativeUnrLibrary NativeUnrHost NativeUnrAdaptive NativeUnrPlatforms
  NativeUnrEveryPlatform NativeUnrKernelMembers.
From CppL Require NativeCxxLogic NativeKernelTrees NativeKernelNormalizationLeaves NativeKernelLinearValues
  NativeKernelLinear NativeUnrRun NativeUnrRunWithin NativeUnrSource NativeUnrMarks.
From CppL Require Import NativeUnrBufferMachine NativeUnrTableMachine NativeUnrTableLogic
  NativeUnrTableTree NativeUnrTableStored NativeUnrTableSearch NativeUnrTableAgreement NativeUnrSpecialSource
  NativeUnrTableCompared NativeUnrTableCallbacks NativeUnrTablePickedHost NativeUnrTableProjection
  NativeUnrTablePicks NativeUnrTableBuilder NativeUnrTableBirth.
From CppL Require NativeUnrTableStable NativeUnrTableFactory.
From CppL Require NativeUnrBufferHost NativeUnrBufferJoin NativeUnrBufferClient
  NativeUnrBufferSource NativeUnrBufferTags NativeUnrBufferEndpoint.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module Keys := NativeKernelLinearValues.
Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation source i pi := (course drawing reply event count (stepping i) pi).
Local Abbreviation evaluate sc env :=
  (NativeUnrSource.eval kernel_names kernel_global kernel_layout kernel_tables
    NativeUnrRun.kernel_marks sc env).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation host_walk := (walk NativeUnrBufferEndpoint.point event non_table_step).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Abbreviation shown i sigma own h cmd K s :=
  (client_at i (at_host i sigma own h cmd K) (sigma,Running cmd K s)).

Definition division_scope := Scope ["Builder::"; ""] "Builder" "kernel/src/linear.cpp" [].
Definition division_expression :=
  EUn UNot (EMember (ECall (EMember (EId "divisions_" []) "try_emplace")
    [EBraced (TyName "TypedTerm" []) [EId "type" []; EId "quotient_term" []]; EBool true]) "second").

Definition type_declaration := SDecl (TyRef (TyConst (TyName "IntType" []))) "type"
  (IEq (EMember (EId "primitive" []) "type")).
Definition quotient_declaration := SDecl (TyConst (TyName "Term" [])) "quotient_term"
  (IEq (ECall (EFunction 235) [EId "PrimOp::Quotient" []; EId "type" [];
    EMember (EId "primitive" []) "arguments"])).

Lemma division_site : exists f frame check yes no rest,
  kernel_function 449 = Some f /\ scope_of f = division_scope /\
  fn_body f = Some (SBlock (SSeq frame (SSeq check (SSeq type_declaration
    (SSeq quotient_declaration (SSeq (SIf false SSkip (CExpr division_expression) yes no) rest)))))).
Proof.
  let decl := eval vm_compute in (kernel_function 449) in
  let code := match decl with Some ?f => f end in
  exists code. do 5 eexists. split; [vm_compute; reflexivity|]. split; reflexivity.
Qed.

Definition division_names a p frame ty q t :=
  [("quotient_term",LObj (RClass C_Term) q); ("type",LRef (RClass C_IntType) ty);
   ("frame",LObj t frame); ("primitive",LRef (RClass C_Prim) p); ("this",LRef RAny (at_cell a))].
Definition division_test a p frame ty q t (k : bool -> command) :=
  evaluate division_scope (division_names a p frame ty q t) division_expression
    (fun r => NativeUnrSource.truth (casts kernel_tables) r k).

Definition division_cont (k : bool -> command) r :=
  NativeUnrSource.field_access false s_second r
    (fun v => NativeUnrSource.truth (casts kernel_tables) v
      (fun b => NativeUnrSource.truth (casts kernel_tables) (RVal (VBool (negb b))) k)).

Lemma test_result : forall k it b,
  division_cont k (RVal (VPair it (VBool b))) = k (negb b).
Proof. intros k it []; reflexivity. Qed.

Definition preparing_key a ty q k :=
  obtain (RLoc ty) (fun typ => obtain (RLoc q) (fun u =>
    initialize kernel_layout (RClass C_TypedTerm) (VInit [typ;u])
      (fun value => Invoke 136 [RLoc (divisions_field a); RVal value; RVal (VBool true)] (division_cont k)))).
Lemma test_text : forall a p frame ty q t k,
  division_test a p frame ty q t k = preparing_key a ty q k.
Proof. intros. reflexivity. Qed.

Definition quotient w s x y := Prim OQuot w s [x;y].
Definition quotient_key w s x y := (w,s,quotient w s x y).
Definition quotient_copy w s x y := copy_needs (enc_of_term (quotient w s x y)).
Definition pending_call a w s x y k :=
  Invoke 136 (division_args (divisions_field a) (quotient_key w s x y))
    (division_cont k).

Lemma quotient_fits : forall w s x y, int_ty_ok w s = true ->
  NativeKernelTrees.term_fits x -> NativeKernelTrees.term_fits y ->
  Keys.key_fits (quotient_key w s x y).
Proof.
  intros * OK X Y. pose proof (Keys.int_ty_ok_width _ _ OK) as Width.
  split; [exact Width|]. cbn [quotient NativeKernelTrees.term_fits every List.length].
  split; [exact Width|]. split; [vm_compute; reflexivity|]. exact (conj X (conj Y I)).
Qed.

Lemma test_loads : forall a p frame ty q t k w s x y,
  NativeKernelTrees.term_fits (quotient w s x y) ->
  exists h f,
    division_test a p frame ty q t k = Load ty h /\
    h (enc_int w (sign_number s)) = Load q f /\
    f (enc_of_term (quotient w s x y)) =
      Acquire (quotient_copy w s x y) (pending_call a w s x y k).
Proof.
  intros * Fits. rewrite test_text. do 2 eexists.
  split; [reflexivity|]. split; [reflexivity|].
  cbv beta. unfold copy at 1. rewrite (NativeKernelTrees.tree_copies _ Fits). reflexivity.
Qed.

Definition division_inputs a p frame t :=
  [("frame",LObj t frame); ("primitive",LRef (RClass C_Prim) p); ("this",LRef RAny (at_cell a))].
Definition division_decl a p frame t kind cur k ret :=
  NativeUnrSource.exec_stmt kernel_names kernel_global kernel_layout kernel_tables
    NativeUnrRun.kernel_marks division_scope kind cur (division_inputs a p frame t)
    (SSeq type_declaration quotient_declaration) k ret.
Definition primitive_args p := [RVal (VEnum E_PrimOp (Z.of_nat (op_number OQuot)));
  RLoc (NativeCxxValue.member p F_type); RLoc (NativeCxxValue.member p F_arguments)].
Definition declaring a p frame t k ret (r : rv) :=
  NativeUnrLibrary.into kernel_layout (RClass C_Term) r
    (fun v => Begin v (fun q =>
      k (division_names a p frame (NativeCxxValue.member p F_type) q t)
        (fun c : control => Leave (ret c)))).

Local Ltac head_cmd :=
  lazymatch goal with |- ?c = ?r => let cmd := eval hnf in c in change (cmd = r) end.

Definition operation_value := VEnum E_PrimOp (Z.of_nat (op_number OQuot)).
Definition type_value w s := enc_int w (sign_number s).
Definition arguments_value x y := VVec (RClass C_Term) (map enc_of_term [x;y]).
Definition vector_copy x y := copy_needs (arguments_value x y).
Definition quotient_value w s x y := enc_of_term (quotient w s x y).
Definition moved_arguments := VVec (RClass C_Term) [].
Definition last_cell n := at_cell (S (S (S n))).

Definition factory_args w s x y :=
  [RVal operation_value; RVal (type_value w s); RVal (arguments_value x y)].

(* The enum is a constant. The remaining two units may run in either
   order. A failing vector copy can suppress the subsequent type read. *)
Definition factory_order p w s x y k cmd :=
  let ty := NativeCxxValue.member p F_type in
  let args := NativeCxxValue.member p F_arguments in
  let call := Invoke 235 (factory_args w s x y) k in
  (exists a b, cmd = Load ty a /\ a (type_value w s) = Load args b /\
    b (arguments_value x y) = Acquire (vector_copy x y) call) \/
  (exists a b, cmd = Load args a /\
    a (arguments_value x y) = Acquire (vector_copy x y) (Load ty b) /\
    b (type_value w s) = call).

Lemma declarations : forall a p frame t kind cur k ret w s x y,
  NativeKernelTrees.term_fits x -> NativeKernelTrees.term_fits y ->
  exists h j, division_decl a p frame t kind cur k ret = Peek (NativeCxxValue.member p F_type) h /\
    h (type_value w s) = Choose j /\
    forall digit, factory_order p w s x y (declaring a p frame t k ret) (j digit).
Proof.
  intros * X Y. do 2 eexists. do 2 (split; [head_cmd; reflexivity|]).
  intro digit. cbv beta.
  lazymatch goal with |- factory_order _ _ _ _ _ _ (in_any_order _ ?us _ _) =>
    let head := eval hnf in us in
    let args := lazymatch head with ?x :: ?tail =>
      let rest := eval hnf in tail in
      lazymatch rest with ?y :: ?rest' =>
        let last := eval hnf in rest' in
        lazymatch last with ?z :: ?endargs => constr:([x;y;z]) end end end in
    change us with args
  end.
  assert (One : digit mod 3 = 0 \/ digit mod 3 = 1 \/ digit mod 3 = 2)
    by (pose proof (Nat.mod_upper_bound digit 3 ltac:(discriminate)); lia).
  assert (Two : digit / 3 mod 2 = 0 \/ digit / 3 mod 2 = 1)
    by (pose proof (Nat.mod_upper_bound (digit/3) 2 ltac:(discriminate)); lia).
  assert (OK : copying (arguments_value x y) = CopyOk)
    by exact (NativeKernelTrees.trees_copy [x;y] (conj X (conj Y I))).
  unfold in_any_order. cbn [List.length NativeCxxOperands.indexed NativeCxxOperands.ordered].
  destruct One as [-> | [-> | ->]]; cbn [NativeCxxOperands.taken_out];
    destruct Two as [-> | ->]; cbn [NativeCxxOperands.taken_out].
  1,3,4: left; do 2 eexists; do 2 (split; [head_cmd; reflexivity|]);
    cbv beta; unfold copy at 1; rewrite OK; head_cmd; reflexivity.
  all: right; do 2 eexists; split; [head_cmd; reflexivity|]; split;
    [cbv beta; unfold copy at 1; rewrite OK; head_cmd; reflexivity|head_cmd; reflexivity].
Qed.

Lemma factory : forall n p w s x y,
  NativeKernelTrees.term_fits x -> NativeKernelTrees.term_fits y ->
  exists a b c d f g h j,
    NativeUnrRun.kernel_enter 235 (primitive_args p) = Begin operation_value a /\
    a (at_cell n) = Load (NativeCxxValue.member p F_type) b /\
    b (type_value w s) = Begin (type_value w s) c /\
    c (at_cell (S n)) = Load (NativeCxxValue.member p F_arguments) d /\
    d (arguments_value x y) = Acquire (vector_copy x y) (Begin (arguments_value x y) f) /\
    f (last_cell n) = Load (at_cell n) g /\
    g operation_value = Load (at_cell (S n)) h /\
    h (type_value w s) = Load (last_cell n) j /\
    j (arguments_value x y) = Write false (last_cell n) moved_arguments
      (Leave (Leave (Leave (Return (RVal (quotient_value w s x y)))))).
Proof.
  intros n p w s x y X Y.
  let decl := eval vm_compute in (kernel_function 235) in
  let code := match decl with Some ?f => f end in
  assert (D : kernel_function 235 = Some code) by (vm_compute; reflexivity);
  pose proof (NativeUnrRunWithin.entered_function 235 code 0%N (primitive_args p) D) as Entry.
  cbn [NativeUnrMarks.variant] in Entry. rewrite Entry. clear Entry D.
  do 8 eexists. do 4 (split; [head_cmd; reflexivity|]).
  split.
  - cbv beta. unfold copy at 1.
    assert (OK : copying (arguments_value x y) = CopyOk)
      by exact (NativeKernelTrees.trees_copy [x;y] (conj X (conj Y I))).
    rewrite OK. head_cmd. reflexivity.
  - do 3 (split; [head_cmd; reflexivity|]). head_cmd. reflexivity.
Qed.

Definition guard_code a p frame t kind cur branch ret :=
  division_decl a p frame t kind cur
    (fun env => NativeUnrSource.test kernel_names kernel_global kernel_layout kernel_tables
       NativeUnrRun.kernel_marks division_scope env (CExpr division_expression) branch) ret.

Definition run_statement kind cur env :=
  NativeUnrSource.exec_stmt kernel_names kernel_global kernel_layout kernel_tables
    NativeUnrRun.kernel_marks division_scope kind cur env.
Definition remaining kind cur yes no rest cont env (test : bool) :=
  then_ (if test then run_statement kind cur env yes (fun _ => done CNext)
                 else run_statement kind cur env no (fun _ => done CNext))
        (run_statement kind cur env rest cont).

Lemma guard_at_site : forall a p frame t kind cur yes no rest cont ret,
  run_statement kind cur (division_inputs a p frame t)
    (SSeq type_declaration (SSeq quotient_declaration
      (SSeq (SIf false SSkip (CExpr division_expression) yes no) rest))) cont ret =
  guard_code a p frame t kind cur (remaining kind cur yes no rest cont) ret.
Proof. intros. reflexivity. Qed.

Definition guard_return a p frame t branch ret r :=
  declaring a p frame t
    (fun env => NativeUnrSource.test kernel_names kernel_global kernel_layout kernel_tables
       NativeUnrRun.kernel_marks division_scope env (CExpr division_expression) branch) ret r.
Definition tail_at a p frame t (branch : links -> bool -> prog control) ret q (b : bool) :=
  branch (division_names a p frame (NativeCxxValue.member p F_type) q t) b
    (fun c : control => Leave (ret c)).
Lemma guard_begin : forall a p frame t branch ret w s x y,
  guard_return a p frame t branch ret (RVal (quotient_value w s x y)) =
    Begin (quotient_value w s x y)
      (fun q => division_test a p frame (NativeCxxValue.member p F_type) q t
         (tail_at a p frame t branch ret q)).
Proof. intros. reflexivity. Qed.

Local Abbreviation stepP := non_table_step.
Local Abbreviation at_reply i u := (on drawing reply event count (stepping i) (table_reply i u)).
Local Abbreviation image := (view NativeUnrBufferSource.kernel_anatomy).

Definition granted i n ds :=
  match serve (actual i) n 0 ds with None => Normal (RVal VUnit) | Some e => Thrown e end.

Lemma paying_copy : forall i sigma own h M n ds k K,
  let c := Acquire ds k in
  let r := granted i n ds in
  let next := (sigma,ends (fun _ => k) K (State M (S n)) r) in
  let host := response_point (actual i) sigma own (ticked h) (fun _ => k) K r 0 in
  shown i sigma own h c K (State M n) ->
  stepP (at_host i sigma own h c K) = Some (RequestAt n 0 ds,host) /\
  (forall u, at_reply i u (sigma,Running c K (State M n)) = Some (RequestAt n 0 ds,next)) /\
  client_at i host next.
Proof.
  intros i sigma own h M n ds k K c r output host Client.
  pose proof (projected_view i sigma (fun _ => c) K own h M n (Normal (RVal VUnit)) Client) as View.
  destruct Client as ([_ Seen] & (G & Lead & Accounts & Tags) & _).
  assert (Tidy : NativeUnrBufferHost.tidy (actual i) own h) by (inversion Seen; assumption).
  assert (Clock : next (client h) = n) by exact (f_equal next View).
  assert (Source : forall u, at_reply i u (sigma,Running c K (State M n)) = Some (RequestAt n 0 ds,output)).
  { intro u. unfold stepping. rewrite pace_on,reply_table.
    cbn [snd fst step c NativeUnrMachine.perform next].
    change (serve (NativeCxxOrderBridge.turning (actual i) u) n 0 ds) with (serve (actual i) n 0 ds).
    unfold output,r,granted. destruct (serve _ _ _ _); reflexivity. }
  split.
  - cbn [stepP at_table calls_table snd fst c].
      unfold NativeUnrBufferEndpoint.stepP, NativeUnrBufferEndpoint.advance, NativeUnrBufferHost.ppace.
    cbn [snd fst c NativeUnrBufferHost.pstep NativeUnrBufferHost.pperform].
    rewrite Clock. unfold host,r,granted. destruct (serve _ _ _ _); reflexivity.
  - split; [exact Source|].
    apply returning; [exact (NativeUnrBufferHost.tidy_ticked _ _ _ Tidy)| |exact Tags|].
    + rewrite NativeUnrBufferClient.ticked_view, View. reflexivity.
    + eexists. split; [exact (NativeUnrBufferJoin.LedNext _ _ _ _ _ _ Lead (Source sigma))|].
      exact Accounts.
Qed.

Definition factory_plan i n (base : nat -> nat) (j : nat) :=
  if Nat.eqb j n then turn (actual i) j else base j.

Lemma choosing_factory : forall i sigma own h M n k K,
  let c := Choose k in
  let d := k (turn (actual i) n) in
  let output := (sigma,Running d K (State M (S n))) in
  let host := at_host i sigma own (ticked h) d K in
  shown i sigma own h c K (State M n) ->
  stepP (at_host i sigma own h c K) = Some (Tick,host) /\
  (forall u, at_reply i (factory_plan i n u) (sigma,Running c K (State M n)) = Some (Tick,output)) /\
  client_at i host output.
Proof.
  intros i sigma own h M n k K c d output host Client.
  pose proof (projected_view i sigma (fun _ => c) K own h M n (Normal (RVal VUnit)) Client) as View.
  destruct Client as ([_ Seen] & (G & Lead & Accounts & Tags) & _).
  assert (Tidy : NativeUnrBufferHost.tidy (actual i) own h) by (inversion Seen; assumption).
  assert (Clock : next (client h) = n) by exact (f_equal next View).
  assert (Source : forall u, at_reply i (factory_plan i n u)
    (sigma,Running c K (State M n)) = Some (Tick,output)).
  { intro u. unfold stepping. rewrite pace_on,reply_table.
    cbn [snd fst step c NativeUnrMachine.perform next NativeCxxOrderBridge.turning turn].
    unfold factory_plan. rewrite Nat.eqb_refl. reflexivity. }
  split.
  - cbn [stepP at_table calls_table snd fst c].
      unfold NativeUnrBufferEndpoint.stepP, NativeUnrBufferEndpoint.advance, NativeUnrBufferHost.ppace.
    cbn [snd fst c NativeUnrBufferHost.pstep NativeUnrBufferHost.pperform].
    rewrite Clock. reflexivity.
  - split; [exact Source|].
    refine (returning i sigma (fun _ => d) K own (ticked h) M (S n) (Normal (RVal VUnit))
      (NativeUnrBufferHost.tidy_ticked _ _ _ Tidy) _ Tags _).
    + rewrite NativeUnrBufferClient.ticked_view, View. reflexivity.
    + eexists. split; [exact (NativeUnrBufferJoin.LedNext _ _ _ _ _ _ Lead (Source sigma))|exact Accounts].
Qed.

Lemma argument_load : forall p x y k K s last F u,
  fetch (memory s) (NativeCxxValue.member p F_arguments) = Some (arguments_value x y) ->
  paired (k (arguments_value x y)) K s last F u ->
  paired (Load (NativeCxxValue.member p F_arguments) k) K s last F u.
Proof.
  intros * Read Tail.
  refine (paired_step _ _ _ (Action Access) _ _ _ _ _ _ _ _ eq_refl Tail).
  - split; [reflexivity|]. intros own T. split; [exact I|].
    change (NativeUnrBufferHost.whole own (NativeCxxValue.member p F_arguments) = false).
    unfold NativeUnrBufferHost.whole. cbn [NativeCxxValue.path NativeCxxValue.member].
    destruct (NativeCxxValue.path p); now rewrite andb_false_r.
  - intros E pick. cbn [step NativeUnrMachine.perform]. now rewrite Read.
Qed.

Definition argument_heap M n w s :=
  (S n,Cell 0 (type_value w s)) :: (n,Cell 0 operation_value) :: M.

Lemma primitive_parts : forall M p op w s x y,
  fetch M p = Some (NativeKernelLinear.enc_prim op w s [x;y]) ->
  fetch M (NativeCxxValue.member p F_type) = Some (type_value w s) /\
  fetch M (NativeCxxValue.member p F_arguments) = Some (arguments_value x y).
Proof. intros * Get. split; eapply NativeCxxLogic.fetch_member; [exact Get|reflexivity|exact Get|reflexivity]. Qed.

Lemma copy_prefix : forall p w s x y k cmd M n K,
  fetch M (NativeCxxValue.member p F_type) = Some (type_value w s) ->
  fetch M (NativeCxxValue.member p F_arguments) = Some (arguments_value x y) ->
  factory_order p w s x y k cmd ->
  exists post,
    paired cmd K (State M (S n)) (Acquire (vector_copy x y) post) K (State M (S n)) /\
    paired post K (State M (S (S n))) (Invoke 235 (factory_args w s x y) k) K (State M (S (S n))).
Proof.
  intros * TypeAt VectorAt [(a & b & -> & Typed & Loaded)|(a & b & -> & Loaded & Typed)].
  - eexists. split; [|apply paired_rest].
    eapply paired_load; [exact TypeAt|reflexivity|intros; discriminate|].
    rewrite Typed. eapply argument_load; [exact VectorAt|]. rewrite Loaded. apply paired_rest.
  - eexists. split.
    + eapply argument_load; [exact VectorAt|]. rewrite Loaded. apply paired_rest.
    + eapply paired_load; [exact TypeAt|reflexivity|intros; discriminate|].
      rewrite Typed. apply paired_rest.
Qed.

(* Parameter slots are installed only after successful conversion. *)
Lemma prepared_factory : forall M n K k w s x y,
  exists f g h j,
    paired (Invoke 235 (factory_args w s x y) k) K (State M (S (S n)))
      (Begin (arguments_value x y) f)
      (Automatic (S (S (S n))) :: Automatic (S (S n)) :: Caller k :: K)
      (State (argument_heap M (S (S n)) w s) (S (S (S (S n))))) /\
    f (at_cell (S (S (S (S n))))) = Load (at_cell (S (S n))) g /\
    g operation_value = Load (at_cell (S (S (S n)))) h /\
    h (type_value w s) = Load (at_cell (S (S (S (S n))))) j /\
    j (arguments_value x y) = Write false (at_cell (S (S (S (S n))))) moved_arguments
      (Leave (Leave (Leave (Return (RVal (quotient_value w s x y)))))).
Proof.
  intros. exact (NativeUnrTableFactory.prepare M (S (S n)) K k OQuot w s [x;y]).
Qed.

Definition arg_stack n call K :=
  Automatic (S n) :: Automatic n :: Caller call :: K.
Definition arg_cell n := S (S (S (S n))).
Definition quotient_cell n := S (arg_cell n).
Definition key_clock n := S (quotient_cell n).
Definition args_in M n w s value := (arg_cell n,Cell 0 value) :: argument_heap M (S (S n)) w s.
Definition quotient_in M n w s x y := (quotient_cell n,Cell 0 (quotient_value w s x y)) :: M.

Lemma vector_landing : forall f g h j M n w s x y K,
  f (at_cell (arg_cell n)) = Load (at_cell (S (S n))) g ->
  g operation_value = Load (at_cell (S (S (S n)))) h ->
  h (type_value w s) = Load (at_cell (arg_cell n)) j ->
  paired (Begin (arguments_value x y) f) K (State (argument_heap M (S (S n)) w s) (arg_cell n))
    (Load (at_cell (arg_cell n)) j) (Automatic (arg_cell n) :: K)
    (State (args_in M n w s (arguments_value x y)) (quotient_cell n)).
Proof.
  intros * Start Op TypeAt.
  exact (NativeUnrTableFactory.begin_terms f g h j M (S (S n)) OQuot w s [x;y] K Start Op TypeAt).
Qed.

Definition vector_exit w s x y :=
  Leave (Leave (Leave (Return (RVal (quotient_value w s x y))))).
Definition guard_tail a p frame t branch ret n :=
  tail_at a p frame t branch ret (at_cell (quotient_cell n)).

Lemma quotient_landing : forall M n K a p frame t branch ret w s x y,
  root p < n -> fetch M (NativeCxxValue.member p F_type) = Some (type_value w s) ->
  NativeKernelTrees.term_fits (quotient w s x y) ->
  let call := guard_return a p frame t branch ret in
  let k := guard_tail a p frame t branch ret n in
  paired (vector_exit w s x y) (Automatic (arg_cell n) :: arg_stack (S (S n)) call K)
    (State (args_in M n w s moved_arguments) (quotient_cell n))
    (Acquire (quotient_copy w s x y) (pending_call a w s x y k))
    (Automatic (quotient_cell n) :: K) (State (quotient_in M n w s x y) (key_clock n)).
Proof.
  intros * Bound TypeAt Fits call k.
  unfold vector_exit, args_in, argument_heap, arg_stack.
  apply paired_leave. apply paired_leave. apply paired_leave.
  refine (paired_step _ _ _ (Action Control) _ _ _ _ _ _ _ _ eq_refl _);
    [split; [reflexivity|intros; exact (conj I eq_refl)]|intros E pick; reflexivity|].
  unfold call. rewrite guard_begin. apply paired_begin. cbn [born next].
  destruct (test_loads a p frame (NativeCxxValue.member p F_type) (at_cell (quotient_cell n)) t
    k w s x y Fits) as (h & j & Start & Typed & Done).
  unfold k,guard_tail in Start. rewrite Start.
  eapply paired_load with (v := type_value w s).
  - cbn [born memory next]. rewrite NativeCxxLogic.fetch_there
      by (cbn [root NativeCxxValue.member]; unfold quotient_cell,arg_cell; lia). exact TypeAt.
  - reflexivity.
  - intros; discriminate.
  - unfold type_value. rewrite Typed. eapply paired_load with (v := quotient_value w s x y).
    + cbn [born memory next]. apply NativeCxxLogic.fetch_here.
    + reflexivity.
    + intros; discriminate.
    + unfold quotient_value. rewrite Done. apply paired_rest.
Qed.

(* The argument vector is an ordinary local. The owner bit is read
   before its birth, so neither the load nor the move writes a buffer. *)
Lemma moving_argument : forall i sigma (own : nat -> bool) h M n K a x y k last,
  let p := at_cell a in
  let c := Load p k in
  let pre := (a,Cell 0 (arguments_value x y)) :: M in
  let post := (a,Cell 0 moved_arguments) :: M in
  let es := [Action Access; ChangeCell false p moved_arguments] in
  own a = false -> k (arguments_value x y) = Write false p moved_arguments last ->
  shown i sigma own h c K (State pre n) ->
  exists h', host_walk (at_host i sigma own h c K) es (at_host i sigma own h' last K) /\
    (forall pi, source i pi (sigma,Running c K (State pre n)) es (sigma,Running last K (State post n))) /\
    shown i sigma own h' last K (State post n).
Proof.
  intros i sigma own h M n K a x y k last.
  exact (NativeUnrTableFactory.move_terms i sigma own h M n K a [x;y] k last).
Qed.

Lemma walks_together : forall y es z, host_walk y es z ->
  forall fs w, host_walk z fs w -> host_walk y (es ++ fs) w.
Proof.
  exact NativeUnrTableFactory.walks_together.
Qed.

Lemma paired_join : forall c K s d L t e F u,
  paired c K s d L t -> paired d L t e F u -> paired c K s e F u.
Proof.
  exact NativeUnrTableFactory.paired_join.
Qed.

Lemma copy_middle : forall a p frame t branch ret M n K w s x y f g h j,
  root p < n -> fetch M (NativeCxxValue.member p F_type) = Some (type_value w s) ->
  NativeKernelTrees.term_fits (quotient w s x y) ->
  f (at_cell (arg_cell n)) = Load (at_cell (S (S n))) g ->
  g operation_value = Load (at_cell (S (S (S n)))) h ->
  h (type_value w s) = Load (at_cell (arg_cell n)) j ->
  j (arguments_value x y) = Write false (at_cell (arg_cell n)) moved_arguments (vector_exit w s x y) ->
  let call := guard_return a p frame t branch ret in
  let k := guard_tail a p frame t branch ret n in
  paired (Begin (arguments_value x y) f) (arg_stack (S (S n)) call K) (State (argument_heap M (S (S n)) w s) (arg_cell n))
    (Acquire (quotient_copy w s x y) (pending_call a w s x y k))
    (Automatic (quotient_cell n) :: K) (State (quotient_in M n w s x y) (key_clock n)).
Proof.
  intros * Bound TypeAt Fits Start Op TypeAt' Moving call k.
  refine (NativeUnrTableFactory.using_vector M (S (S n)) K call OQuot w s [x;y]
    f g h j _ _ _ Start Op TypeAt' Moving _).
  exact (quotient_landing M n K a p frame t branch ret w s x y Bound TypeAt Fits).
Qed.

(* The same event sequence and remaining operand picks reach the
   physical client and the marked program. A refusal keeps its exact
   stack. The first request precedes the call to Term::primitive. *)
Definition argument_endpoint i initial start sigma own qs area gq tree dt g key k K M n r :=
  let p := receiver area in
  let v := Keys.enc_key key in
  let call := Invoke 136 (division_args p key) k in
  let dst := (sigma,ends (fun _ => call) K (State M n) r) in
  exists es entry,
    let final := response_point (actual i) sigma own entry (fun _ => call) K r 0 in
    requests es = qs /\ host_walk initial es final /\
    (forall u, through_call i start (table_reply i u) es dst) /\
    client_at i final dst /\ linked area entry gq tree dt g /\
    map_at T_divisions (rows tree) g (State M n) p /\
    match r with
    | Normal _ => NativeUnrTableStable.restored area entry gq tree dt sigma v k K own M n (actual i)
    | Thrown e => caused (actual i) es e
    end.

Lemma fields_unchanged : forall M n g tree a w s x y,
  a < n -> map_at T_divisions (rows tree) g (State M n) (divisions_field a) ->
  map_at T_divisions (rows tree) g (State (argument_heap M n w s) (S (S n))) (divisions_field a) /\
  map_at T_divisions (rows tree) g (State (quotient_in M n w s x y) (key_clock n)) (divisions_field a).
Proof.
  intros * Bound Map. split.
  - unfold argument_heap. eapply fresh_map with (n := S n); [change (a <> S n); lia|].
    eapply fresh_map with (n := n); [change (a <> n); lia|exact Map].
  - unfold quotient_in. eapply fresh_map with (n := n);
      [change (a <> quotient_cell n); unfold quotient_cell,arg_cell; lia|exact Map].
Qed.

(* The shape of division_args, the bounds for the comparator and the
   branch after insertion all come from the caller of try_emplace.
   Neither evaluation of a key nor the move of the private argument
   vector changes a Builder field. *)
Theorem division_arguments : forall i sigma own h M n K a p frame t kind cur branch ret
    op w s x y cq A B operation claim gq tree dt g,
  let area := Site (divisions_field a) cq A B operation claim in
  let code := guard_code a p frame t kind cur branch ret in
  let initial := at_host i sigma own h code K in
  let start := (sigma,Running code K (State M n)) in
  client_at i initial start -> linked area h gq tree dt g ->
  fetch M p = Some (NativeKernelLinear.enc_prim op w s [x;y]) ->
  int_ty_ok w s = true -> NativeKernelTrees.term_fits x -> NativeKernelTrees.term_fits y ->
  let key := quotient_key w s x y in
  let after := guard_tail a p frame t branch ret n in
  let k := division_cont after in
  let first := (S n,0,vector_copy x y) in
  let second := (key_clock n,0,quotient_copy w s x y) in
  Keys.key_fits key /\
  (forall it b, k (RVal (VPair it (VBool b))) = after (negb b)) /\
  exists pre cmd ready,
  let chosen := at_host i sigma own ready cmd K in
  let selected := (sigma,Running cmd K (State M (S n))) in
  requests pre = [] /\ host_walk initial pre chosen /\
  (forall base, source i (table_reply i (factory_plan i n base)) start pre selected) /\
  match serve (actual i) (S n) 0 (vector_copy x y) with
  | Some e =>
      argument_endpoint i chosen selected sigma own [first] area gq tree dt g key k
        K M (S (S n)) (Thrown e)
  | None =>
      argument_endpoint i chosen selected sigma own [first;second] area gq tree dt g key k
        (Automatic (quotient_cell n) :: K) (quotient_in M n w s x y) (S (key_clock n))
        (granted i (key_clock n) (quotient_copy w s x y))
  end.
Proof.
  intros i sigma own h M n K a p frame t kind cur branch ret op w s x y cq A B operation claim
    gq tree dt g area code initial start Client Link Get OK X Y key after k first second.
  pose proof (quotient_fits _ _ _ _ OK X Y) as Fits.
  split; [exact Fits|]. split; [exact (test_result after)|].
  pose proof (running_below _ _ _ _ _ _ _ _ Client) as Low.
  pose proof (NativeKernelNormalizationLeaves.fetch_root_below _ _ _ _ Low Get) as Bound.
  pose proof (projected_view i sigma (fun _ => code) K own h M n (Normal (RVal VUnit)) Client) as View.
  assert (Tidy : NativeUnrBufferHost.tidy (actual i) own h)
    by (destruct Client as ([_ Seen] & _); inversion Seen; assumption).
  pose proof (linked_view _ _ _ _ _ _ _ _ _ Link Tidy View) as Map.
  assert (Below : a < n) by (destruct Map as (v & Read & _); exact (Low a _ Read)).
  destruct (fields_unchanged M n g tree a w s x y Below Map) as [FirstMap SecondMap].
  destruct (primitive_parts _ _ _ _ _ _ _ Get) as [TypeAt VectorAt].
  destruct (declarations a p frame t kind cur
    (fun env => NativeUnrSource.test kernel_names kernel_global kernel_layout kernel_tables
       NativeUnrRun.kernel_marks division_scope env (CExpr division_expression) branch) ret w s x y X Y)
    as (read & j & Start & Loaded & Orders).
  assert (Go : paired code K (State M n) (Choose j) K (State M n)).
  { unfold code,guard_code. rewrite Start.
    eapply paired_peek; [exact TypeAt|intros; discriminate|].
    rewrite Loaded. apply paired_rest. }
  destruct (Go i sigma own h Client) as (pre & old & Nothing & Walk0 & Earlier & Choosing).
  destruct (choosing_factory i sigma own old M n j K Choosing) as (Host & Step & Chosen).
  set (cmd := j (turn (actual i) n)).
  exists (pre ++ [Tick]),cmd,(ticked old).
  split; [unfold requests in *; rewrite flat_map_app,Nothing; reflexivity|].
  split; [exact (walk_last _ _ _ Walk0 _ _ Host)|]. split.
  { intro base. eapply course_app; [exact (Earlier _)|]. econstructor; [exact (Step _)|constructor]. }
  destruct (copy_prefix p w s x y (guard_return a p frame t branch ret) cmd M n K TypeAt VectorAt
    (Orders _)) as (post & FirstPart & Next).
  destruct (FirstPart i sigma own (ticked old) Chosen) as (es & saved & Paid & Walk & Before & At).
  pose proof (running_link _ _ _ _ _ _ _ _ _ _ _ _ _ _ Link At
    (map_clock _ _ _ _ _ (S n) Map)) as LinkOne.
  destruct (paying_copy _ _ _ _ _ _ _ _ _ At) as (Asked & Source & Client1).
  unfold granted in Asked, Source, Client1.
  destruct (serve (actual i) (S n) 0 (vector_copy x y)) as [err|] eqn:Serve.
  - exists (es ++ [RequestAt (S n) 0 (vector_copy x y)]),(ticked saved).
    split; [unfold requests in *; rewrite flat_map_app, Paid; reflexivity|].
    split; [exact (walk_last _ _ _ Walk _ _ Asked)|]. split.
    + intro u. apply keep_course; [|intros [Bad|Bad]; discriminate].
      eapply course_app; [exact (Before _)|]. econstructor; [exact (Source _)|constructor].
    + split; [exact Client1|]. split; [exact LinkOne|]. split; [exact (map_clock _ _ _ _ _ (S (S n)) Map)|].
      exists (S n),0,(vector_copy x y). split; [apply in_or_app; right; left; reflexivity|exact Serve].
  - destruct (prepared_factory M n K (guard_return a p frame t branch ret) w s x y)
      as (f & g1 & g2 & g3 & Call & Op & Typ & Args & Moving).
    pose proof (copy_middle a p frame t branch ret M n K w s x y f g1 g2 g3 Bound
      TypeAt (proj2 Fits) Op Typ Args Moving) as Middle.
    destruct (paired_join _ _ _ _ _ _ _ _ _ Next
      (paired_join _ _ _ _ _ _ _ _ _ Call Middle) i sigma own (ticked saved) Client1) as (fs & stored & Free & Walk2 & During & At2).
    pose proof (running_link _ _ _ _ _ _ _ _ _ _ _ _ _ _ Link At2 SecondMap) as LinkTwo.
    destruct (paying_copy _ _ _ _ _ _ _ _ _ At2) as (Asked2 & Source2 & Client2).
    exists (es ++ RequestAt (S n) 0 (vector_copy x y) ::
                  fs ++ [RequestAt (key_clock n) 0 (quotient_copy w s x y)]),(ticked stored).
    split.
    + unfold requests in *. rewrite flat_map_app, Paid. cbn [flat_map]. rewrite flat_map_app, Free. reflexivity.
    + split.
      * eapply walks_together; [exact Walk|]. econstructor; [exact Asked|].
        exact (walk_last _ _ _ Walk2 _ _ Asked2).
      * split.
        -- intro u. apply keep_course.
           ++ eapply course_app; [exact (Before _)|]. econstructor; [exact (Source _)|].
              eapply course_app; [exact (During _)|]. econstructor; [exact (Source2 _)|constructor].
           ++ destruct (granted _ _ _); intros [Bad|Bad]; discriminate.
        -- split; [exact Client2|]. split; [exact LinkTwo|]. split; [exact SecondMap|].
           unfold granted in Client2 |- *.
           destruct (serve (actual i) (key_clock n) 0 (quotient_copy w s x y)) as [err|] eqn:Serve2.
           ++ exists (key_clock n),0,(quotient_copy w s x y). split; [|exact Serve2].
              apply in_or_app. right. right. apply in_or_app. right. left. reflexivity.
           ++ assert (Ready : client_at i
                (invoked (actual i) sigma (divisions_field a) (Keys.enc_key key) k
                  (Automatic (quotient_cell n) :: K) own (ticked stored))
                (sigma,Running (Invoke 136 (division_args (divisions_field a) key) k)
                  (Automatic (quotient_cell n) :: K) (State (quotient_in M n w s x y) (S (key_clock n)))))
                by exact Client2.
              destruct (entering _ _ _ _ _ _ _ _ _ _ Ready) as (T & Visible & Tags & _).
              pose proof (separate_map _ _ _ _ _ _ _ Tags SecondMap (divisions_owner a)) as Plain.
              exists g. split; [exact LinkTwo|]. split; [exact SecondMap|].
              split; [exact (caller_below _ _ _ _ _ T Visible)|].
              pose proof (map_clock _ _ _ _ _ (S (key_clock n)) SecondMap) as FinalMap.
              unfold launch_site,area.
              rewrite (dispatch_exact _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FinalMap (divisions_owner a) Visible Plain).
              reflexivity.
Qed.
