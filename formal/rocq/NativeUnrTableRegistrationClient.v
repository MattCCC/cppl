(* Recover the physical FrameBuffer client at the division call selected
   inside Builder::variable, along the actual marked trace. *)
From Stdlib Require Import List String Bool ZArith Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxSemantics
  NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelInterface NativeKernelLinearState NativeKernelOrderedTable
  NativeUnrTarget NativeUnrMachine NativeUnrLibrary NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform
  NativeUnrKernelMembers NativeUnrPlatforms NativeUnrBufferMachine NativeUnrTableStored
  NativeUnrTableLogic NativeUnrTableSearch NativeUnrTableAgreement NativeUnrTableCallbacks
  NativeUnrTablePickedDivisions NativeUnrTablePickedHost NativeUnrTableProjection NativeUnrTablePicks
  NativeUnrTableBuilder NativeUnrTableBirth NativeUnrTableArguments NativeUnrTableDepth NativeUnrTableRegistration
  NativeUnrTableRegistrationInput NativeUnrTableRegistrationFlow NativeUnrTableRegistrationBound.
From CppL Require Syntax NativeCxxLogic NativeCxxOperands NativeCxxInteger NativeKernelLinear NativeKernelValues
  NativeKernelTrees NativeUnrTableTurns NativeUnrBufferAgreement NativeUnrBufferEndpoint
  NativeUnrBufferHost NativeUnrBufferClient NativeUnrBufferEvidence NativeUnrBufferClosures
  NativeUnrTableStable NativeKernelLinearRanges NativeUnrBufferCalls NativeUnrBufferSteps
  NativeUnrBufferSource NativeUnrBufferTags NativeUnrBufferJoin
  NativeUnrRun NativeUnrRunWithin NativeUnrSource NativeUnrMarks NativeKernelProjectionApart NativeCxxHeapLogic.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation host_walk := (walk NativeUnrBufferEndpoint.point event non_table_step).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Abbreviation source i pi := (course drawing reply event count (stepping i) pi).
Local Abbreviation fuel_place a := (NativeCxxValue.member (at_cell a) F_fuel_).
Local Abbreviation shown i sigma own h cmd K s :=
  (client_at i (at_host i sigma own h cmd K) (sigma,Running cmd K s)).
Local Abbreviation whole := NativeUnrBufferHost.whole.
Local Abbreviation node_of p := (NativeCxxValue.member p F_node).

Local Abbreviation actual_step := non_table_step.
Local Abbreviation fault i sigma :=
  ((actual i,(sigma,NativeUnrBufferHost.PStopped Undefined)) : NativeUnrBufferEndpoint.point).

(* Unlike the nested vector of arguments, factors is passed by reference.
   A whole owned vector is a stray access. Keep the actual fault in that
   case, even though the source projection can still read the vector. *)
Lemma factor_step : forall i sigma own h p k K s xs,
  let c := Load p k in let next := k (VVec (RClass C_Term) xs) in
  let before := at_host i sigma own h c K in let d := (sigma,Running c K s) in
  fetch (memory s) p = Some (VVec (RClass C_Term) xs) ->
  shown i sigma own h c K s ->
  (forall r, stepping i r d = Some (Action Access,(sigma,Running next K s))) /\
  shown i sigma own h next K s /\
  if whole own p then
    actual_step before = Some (Fault Access,fault i sigma) /\
    forall pi, NativeUnrBufferCalls.amissed i pi d
  else actual_step before = Some (Action Access,at_host i sigma own h next K).
Proof.
  intros * Read ((_ & Seen) & (G & Lead & Accounts & Tags) & _).
  assert (Source : forall r, stepping i r d = Some (Action Access,(sigma,Running next K s))).
  { intros r. unfold d,c,stepping,pace. cbn [step NativeUnrMachine.perform fst snd].
    rewrite Read. reflexivity. }
  split; [exact Source|].
  cbn [snd] in Seen. inversion Seen as [cmd L held entry T| | |]; subst.
  split.
  - split; [split; [reflexivity|constructor; exact T]|]. split; [|exact I].
    eexists. split; [exact (NativeUnrBufferJoin.LedNext _ _ _ (reply_at (actual i) 0) _ _ Lead (Source _))|].
    split; [apply NativeUnrBufferSteps.accounts_step; [exact Accounts|exact I]|exact Tags].
  - unfold before,c. cbn [actual_step at_table calls_table snd fst].
    unfold NativeUnrBufferEndpoint.stepP,NativeUnrBufferEndpoint.advance,NativeUnrBufferHost.ppace.
    cbn [fst snd NativeUnrBufferHost.pstep NativeUnrBufferHost.pperform].
    destruct (whole own p) eqn:Owned.
    + split; [reflexivity|]. intro pi.
      exact (NativeUnrBufferSteps.stray_amiss _ pi _ _ _ Accounts Lead Owned).
    + destruct (resolve NativeUnrBufferSource.kernel_anatomy own h p) as [l|] eqn:Spot.
      * rewrite (NativeUnrBufferClient.resolve_reads _ _ _ _ Spot
          (NativeUnrBufferHost.whole_false _ _ Owned)) in Read.
        rewrite Read. reflexivity.
      * rewrite (NativeUnrBufferClient.resolve_none _ _ _ Spot) in Read. discriminate.
Qed.

Definition crosses_factors factors c K s d L t :=
  exists k J u xs, paired c K s (Load factors k) J u /\
    fetch (memory u) factors = Some (VVec (RClass C_Term) xs) /\
    paired (k (VVec (RClass C_Term) xs)) J u d L t.

(* client_at describes the endpoint projection. The walk records
   exactly which steps of that projection the concrete host executes. *)
Definition physical i sigma own h c K factors es h' d L :=
  let initial := at_host i sigma own h c K in
  if whole own factors then
    exists prefix rest, es = prefix ++ (Action Access :: rest) /\
      host_walk initial (prefix ++ [Fault Access]) (fault i sigma)
  else host_walk initial es (at_host i sigma own h' d L).

Lemma read_factors : forall factors c K s d L t, crosses_factors factors c K s d L t ->
  forall i sigma own h, shown i sigma own h c K s ->
  exists es h', requests es = [] /\ shown i sigma own h' d L t /\
    (forall pi, source i pi (sigma,Running c K s) es (sigma,Running d L t)) /\
    physical i sigma own h c K factors es h' d L /\
    (whole own factors = true -> forall pi, NativeUnrBufferCalls.amissed i pi (sigma,Running c K s)).
Proof.
  intros * (k & J & u & xs & First & Read & Last) i sigma own h Client.
  destruct (First i sigma own h Client) as (prefix & before & Quiet & Walk & Logical & Reading).
  destruct (factor_step _ _ _ _ _ _ _ _ _ Read Reading) as (Source & Ready & Step).
  destruct (Last i sigma own before Ready) as (rest & done & Free & Tail & After & At).
  exists (prefix ++ Action Access :: rest),done. split.
  { unfold requests in *. rewrite flat_map_app, Quiet. exact Free. }
  split; [exact At|]. split.
  { intros pi. eapply course_app; [exact (Logical _)|]. econstructor; [exact (Source _)|exact (After _)]. }
  unfold physical. destruct (whole own factors) eqn:Held.
  - destruct Step as [Faulted Stray]. split.
    + exists prefix,rest. split; [reflexivity|]. eapply walk_last; eassumption.
    + intros _ pi. destruct (Stray pi) as (es & y & Next & Wayward).
      exists (prefix ++ es),y. split; [eapply course_app; [exact (Logical pi)|exact Next]|exact Wayward].
  - split; [|discriminate]. eapply walks_together; [exact Walk|]. econstructor; eassumption.
Qed.

Lemma paired_part : forall p st cl k K s d L t, lookup (root p) (memory s) = Some cl ->
  current p cl = true ->
  paired (k (extend (generation cl) p st)) K s d L t -> paired (Part p st k) K s d L t.
Proof.
  intros * Get Valid Next.
  refine (paired_step _ _ _ (Action Access) _ _ _ _ _ _ _ _ eq_refl Next).
  - split; [reflexivity|intros; exact (conj I eq_refl)].
  - intros E pick. cbn [step NativeUnrMachine.perform]. rewrite Get, Valid. reflexivity.
Qed.

Lemma paired_choice : forall k K s d L t, (forall n, k n = k 0) ->
  paired (k 0) K (tick s) d L t -> paired (Choose k) K s d L t.
Proof.
  intros * Same Next.
  refine (paired_step _ _ _ Tick _ _ _ _ _ _ _ _ eq_refl Next).
  - split; [reflexivity|intros; exact (conj I eq_refl)].
  - intros E pick. cbn [step NativeUnrMachine.perform]. rewrite Same. reflexivity.
Qed.

Lemma paired_vector : forall p c xs k K s d L t, NativeCxxValue.path p <> [] ->
  fetch (memory s) p = Some (VVec (RClass c) xs) ->
  paired (k (VVec (RClass c) xs)) K s d L t -> paired (Load p k) K s d L t.
Proof.
  intros * Sub Read Next.
  refine (paired_step _ _ _ (Action Access) _ _ _ _ _ _ _ _ eq_refl Next).
  - split; [reflexivity|]. intros own _.
    split; [exact I|]. cbn [NativeUnrBufferHost.strayb]. unfold whole.
    destruct (NativeCxxValue.path p); [contradiction|apply andb_false_r].
  - intros E pick. cbn [step NativeUnrMachine.perform]. rewrite Read. reflexivity.
Qed.

Module SelectorSteps.
Ltac next_command :=
  lazymatch goal with |- paired ?cmd ?K ?s ?last ?F ?u =>
    let cmd := eval hnf in cmd in change (paired cmd K s last F u)
  end.

(* Both policies consume a turn, which may have distinct digits.
   The two scalar orders have exactly the same residual command. *)
Ltac scalar_order :=
  next_command; apply paired_choice;
    [let n := fresh "choice" in let H := fresh "Order" in
      intro n; cbv beta;
      assert (H : n mod 2 = 0 \/ n mod 2 = 1)
        by (pose proof (Nat.mod_upper_bound n 2 ltac:(discriminate)); lia);
      unfold in_any_order; cbn [map List.length NativeCxxOperands.indexed NativeCxxOperands.ordered];
      destruct H as [-> | ->]; cbn [NativeCxxOperands.taken_out];
      rewrite Nat.mod_1_r; reflexivity|].

Ltac local_pointer :=
  next_command; eapply paired_load;
    [unfold fetch; cbn [born memory next tick root at_cell lookup]; rewrite Nat.eqb_refl; reflexivity
    |reflexivity|intros; discriminate|].

Ltac access :=
  next_command; refine (paired_step _ _ _ (Action Access) _ _ _ _ _ _ _ _ eq_refl _);
    [split; [reflexivity|intros; exact (conj I eq_refl)]
    |unfold fixed; intros; cbn [step NativeUnrMachine.perform];
     try rewrite (proj2 (NativeCxxOperands.heap_same_iff _ _) eq_refl); reflexivity|].

Ltac read_pointer ptr :=
  access; next_command; rewrite ptr; local_pointer; local_pointer; access.

Ltac read_operation bound prim :=
  next_command; eapply paired_load;
    [cbn [born memory next tick]; rewrite NativeCxxLogic.fetch_there by exact (Nat.lt_neq _ _ bound);
      eapply NativeCxxLogic.fetch_member; [exact prim|reflexivity]
    |reflexivity|intros; discriminate|].
End SelectorSteps.
Import SelectorSteps.

(* Both nested calls have the same test and failure statement.  Keep the
   continuation with its automatic objects and its enclosing block exits
   so that a response can resume the same invocation of variable. *)
Definition definition_test := CExpr (EUn UNot (EId "defined" [])).
Definition definition_error :=
  SBlock (SReturn (Some (ECall (EId "std::unexpected" [])
    [ECall (EMember (EId "defined" []) "error") []]))).

Definition define_after (nested : bool) a index key frame t ty factors term single kind cur
    result yes no (cont : links -> prog control) ret n (r : rv) : command :=
  let env := selector_inputs a index key frame t ty factors term single in
  let inner := ("primitive",LObj RPtr (at_cell n)) :: env in
  let deref := EUn UDeref (EId "primitive" []) in
  let init := IEq (if nested then ECall (EMethod EThis true 89 449) [deref]
                  else ECall (EMethod EThis true 89 448) [EId "index" []; deref]) in
  let typ := declared_type kernel_names kernel_global kernel_tables division_scope
    (NativeUnrSource.declared inner) RAny init in
  into kernel_layout RAny r (fun v =>
    let body := NativeUnrSource.with_object kernel_tables NativeUnrRun.kernel_marks None RAny v
      (fun slot => NativeUnrSource.test kernel_names kernel_global kernel_layout kernel_tables
        NativeUnrRun.kernel_marks division_scope (("defined",LObj typ slot) :: inner) result
        (fun entries choice =>
          if choice then run_statement kind cur entries yes (fun _ => done CNext)
          else run_statement kind cur entries no (fun _ => done CNext))) in
    let block := then_ (then_ body (done CNext)) (done CNext) in
    let branch := if nested then then_ block (done CNext) else block in
    then_ (then_ branch (done CNext)) (done CNext)
      (fun u => Leave ((match u with CNext => cont env | _ => done u end) ret))).

Lemma selection_crosses_exact : forall a index key frame t ty factors term single kind cur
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
  let k := define_after true a index key frame t ty factors term single kind cur result yes no cont ret n in
    let after := State ((n,Cell 0 (VPtr (Some p))) :: M) (selector_clock n op) in
    crosses_factors factors c K (State M n) (division_entry a p k) (Automatic n :: K) after.
Proof.
  intros a index key frame t ty factors term single kind cur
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
  do 4 eexists. split.
  { next_command. eapply paired_load; [exact Node|reflexivity|intros; discriminate|].
    next_command. eapply paired_part; [exact Get|exact Valid|].
    next_command. apply paired_begin.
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
    subst marks. next_command. apply paired_rest. }
  split.
  { cbn [born memory next]. rewrite NativeCxxLogic.fetch_there by exact
      (Nat.lt_neq _ _ (NativeCxxLogic.fetch_root _ _ _ _ Factors Low)). exact Factors. }
  remember NativeUnrRun.kernel_marks as marks eqn:Marks.
  local_pointer.
  assert (Ptr : NativeUnrMarks.iterator_here marks division_scope (EId "primitive" []) = false)
    by (rewrite Marks; vm_compute; reflexivity).
  scalar_order. read_pointer Ptr.
  next_command. eapply paired_load;
    [cbn [born memory next tick]; rewrite NativeCxxLogic.fetch_there by exact (Nat.lt_neq _ _ Root);
      exact (proj1 (primitive_parts _ _ _ _ _ _ _ Primitive))|reflexivity|intros; discriminate|].
  next_command. eapply paired_load;
    [cbn [born memory next tick]; rewrite NativeCxxLogic.fetch_there by exact
      (Nat.lt_neq _ _ (NativeCxxLogic.fetch_root _ _ _ _ Ty Low)); exact Ty|reflexivity|intros; discriminate|].
  destruct (NativeKernelValues.int_compares w (sign_number s) w (sign_number s)) as (b & B & [_ Yes]).
  specialize (Yes (conj eq_refl eq_refl)). subst b. next_command. unfold type_value. rewrite B.
  scalar_order. read_pointer Ptr. read_operation Root Primitive.
  destruct Ops as [-> | ->].
  all: scalar_order; read_pointer Ptr; read_operation Root Primitive.
  2: scalar_order; read_pointer Ptr; read_operation Root Primitive.
  all: next_command; rewrite Ptr; local_pointer; local_pointer.
  all: assert (Args : NativeUnrMarks.table_here marks division_scope
       (EArrow (EId "primitive" []) "arguments") = false) by (rewrite Marks; vm_compute; reflexivity).
  all: next_command; rewrite Args.
  all: next_command; eapply paired_vector;
    [|cbn [born memory next tick]; rewrite NativeCxxLogic.fetch_there by exact (Nat.lt_neq _ _ Root);
      exact (proj2 (primitive_parts _ _ _ _ _ _ _ Primitive))|].
  all: try solve [unfold NativeCxxValue.member,extend; cbn [NativeCxxValue.path];
    destruct (NativeCxxValue.path term); discriminate].
  all: local_pointer; local_pointer.
  all: subst marks; next_command; eapply paired_peek;
    [cbn [born memory next tick]; rewrite NativeCxxLogic.fetch_there by exact
      (Nat.lt_neq _ _ (NativeCxxLogic.fetch_root _ _ _ _ Builder Low)); exact Builder|intros; discriminate|].
  all: next_command; apply paired_rest.
Qed.

Corollary selection_crosses : forall a index key frame t ty factors term single kind cur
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
    crosses_factors factors c K (State M n) (division_entry a p k) (Automatic n :: K) after.
Proof.
  intros * Get Term Factors Ty Builder Low Ops.
  exists (define_after true a index key frame t ty factors term single kind cur result yes no cont ret n).
  exact (selection_crosses_exact a index key frame t ty factors term single kind cur
    conversion result yes no cont ret M n K cl op w s x y factor fields Get Term Factors Ty Builder Low Ops).
Qed.

Lemma advance_course : forall i pi sigma tau c K s es end_cmd F u,
  source i pi (sigma,Running c K s) es (tau,Running end_cmd F u) ->
  F <> K -> forall e d J t, fixed c K s e d J t ->
  exists picks rest, source i pi (picks,Running d J t) rest (tau,Running end_cmd F u).
Proof.
  intros * Path More * Fixed.
  inversion Path as [|? event z remaining ? First Tail]; subst; [contradiction|].
  unfold stepping in First. rewrite pace_on in First. cbn [fst snd] in First.
  rewrite (exact_step _ _ _ _ _ _ _ Fixed) in First. injection First as <- <-.
  eexists. eexists. exact Tail.
Qed.

Local Ltac source_head path :=
  lazymatch type of path with
  | source ?i ?pi (?sigma,Running ?c ?K ?s) ?es ?z =>
      let cmd := eval hnf in c in change (source i pi (sigma,Running cmd K s) es z) in path
  end.

Local Ltac leading_step path tac :=
  source_head path;
  let Eq := fresh "Depth" in let rho := fresh "picks" in
  let rest := fresh "rest" in let More := fresh "More" in
  edestruct (advance_course _ _ _ _ _ _ _ _ _ _ _ path) as (rho & rest & More);
  [intro Eq; apply (f_equal (@List.length _)) in Eq; cbn [List.length] in Eq; lia
  |unfold fixed; intros; cbn [step NativeUnrMachine.perform memory]; tac; reflexivity
  |clear path; rename More into path].

(* The witness from bound_to_selection is existential. Two candidate
   division entries of the same course at the same clock coincide.
   Before another such entry, the recursion scope must be born. *)
Lemma division_once : forall i pi sigma tau a p k k' K M n es op w s x y fuel,
  fetch M p = Some (NativeKernelLinear.enc_prim op w s [x;y]) ->
  fetch M (fuel_place a) = Some (enc_fuel fuel) ->
  source i pi (sigma,Running (division_entry a p k) K (State M n)) es
              (tau,Running (division_entry a p k') K (State M n)) -> es = [].
Proof.
  intros * Prim Fuel Path.
  destruct division_method_site as (yes & no & rest & Decl).
  inversion Path as [|? event z remaining ? First Tail]; subst; [reflexivity|].
  unfold stepping in First. rewrite pace_on, NativeUnrCalls.same_entered in First.
  cbn [fst snd step NativeUnrMachine.perform division_entry] in First.
  injection First as <- <-. rewrite (entry_primitive _ _ _ Decl) in Tail.
  leading_step Tail ltac:(rewrite Prim).
  leading_step Tail ltac:(rewrite Fuel).
  leading_step Tail ltac:(idtac).
  lazymatch type of Tail with source _ _ (_,Running ?cmd _ _) _ _ =>
    change cmd with (NativeUnrRun.kernel_enter 24 [RLoc (fuel_place a)]) in Tail
  end.
  let decl := eval vm_compute in (kernel_function 24%positive) in
  let code := match decl with Some ?f => f end in
  assert (Found : kernel_function 24%positive = Some code) by (vm_compute; reflexivity);
  pose proof (NativeUnrRunWithin.entered_function _ _ 0%N [RLoc (fuel_place a)] Found) as Entry;
  cbn [NativeUnrMarks.variant] in Entry; rewrite Entry in Tail; clear Entry Found.
  leading_step Tail ltac:(idtac).
  leading_step Tail ltac:(idtac).
  pose proof (proj1 (proj2 (course_interval _ _ _ _ _ Tail
    ltac:(intros [Bad|Bad]; discriminate)))) as Time.
  change (S n <= n) in Time. lia.
Qed.

(* The concrete trace chosen for the selector must be the one that
   bound_to_selection already produced, with its precise continuation
   and remaining machine picks. *)
Theorem selection_client_exact : forall i pi sigma own h a index key frame t ty factors term single kind cur
    conversion result yes no cont ret M n K cl op w s x y factor fields fuel es tau k,
  let c := select_code a index key frame t ty factors term single kind cur conversion result yes no cont ret in
  let p := prim_at term (generation cl) in
  let u := State ((n,Cell 0 (VPtr (Some p))) :: M) (selector_clock n op) in
  let call := division_entry a p k in let L := Automatic n :: K in
  shown i sigma own h c K (State M n) ->
  lookup (root term) M = Some cl ->
  fetch M term = Some (enc_of_term (Syntax.Prim op w s [x;y])) ->
  fetch M factors = Some (VVec (RClass C_Term) [factor]) ->
  fetch M ty = Some (type_value w s) ->
  fetch M (at_cell a) = Some (VObj C_Builder fields) ->
  fetch M (fuel_place a) = Some (enc_fuel fuel) ->
  fetch (memory u) p = Some (NativeKernelLinear.enc_prim op w s [x;y]) ->
  (op = Syntax.OQuot \/ op = Syntax.ORem) ->
  source i pi (sigma,Running c K (State M n)) es (tau,Running call L u) ->
  k = define_after true a index key frame t ty factors term single kind cur result yes no cont ret n /\
  tau = sigma /\ exists saved, shown i tau own saved call L u /\
    physical i sigma own h c K factors es saved call L /\
    (whole own factors = true -> forall policy,
      NativeUnrBufferCalls.amissed i policy (sigma,Running c K (State M n))).
Proof.
  intros * Client Get Term Factors Ty Builder Fuel Prim Ops Path.
  pose proof (running_below _ _ _ _ _ _ _ _ Client) as Low.
  assert (After : fetch (memory u) (fuel_place a) = Some (enc_fuel fuel)).
  { cbn [u memory]. rewrite NativeCxxLogic.fetch_there; [exact Fuel|].
    exact (Nat.lt_neq _ _ (NativeCxxLogic.fetch_root _ _ _ _ Fuel Low)). }
  pose proof (selection_crosses_exact a index key frame t ty factors term single kind cur
    conversion result yes no cont ret M n K cl op w s x y factor fields Get Term Factors Ty Builder Low Ops)
      as Cross.
  destruct (read_factors _ _ _ _ _ _ _ Cross _ _ _ _ Client)
    as (trace & saved & _ & End & Source & Walk & Bad).
  destruct (compare_paths _ _ _ _ _ Path _ _ (Source pi)) as (rest & [[Eq Tail]|[Eq Tail]]).
  all: pose proof (division_once _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Prim After Tail) as ->.
  all: rewrite app_nil_r in Eq; inversion Tail; subst; split; [reflexivity|].
  all: split; [reflexivity|exists saved; now split].
Qed.

Corollary selection_client : forall i pi sigma own h a index key frame t ty factors term single kind cur
    conversion result yes no cont ret M n K cl op w s x y factor fields fuel es tau k,
  let c := select_code a index key frame t ty factors term single kind cur conversion result yes no cont ret in
  let p := prim_at term (generation cl) in
  let u := State ((n,Cell 0 (VPtr (Some p))) :: M) (selector_clock n op) in
  let call := division_entry a p k in let L := Automatic n :: K in
  shown i sigma own h c K (State M n) ->
  lookup (root term) M = Some cl ->
  fetch M term = Some (enc_of_term (Syntax.Prim op w s [x;y])) ->
  fetch M factors = Some (VVec (RClass C_Term) [factor]) ->
  fetch M ty = Some (type_value w s) ->
  fetch M (at_cell a) = Some (VObj C_Builder fields) ->
  fetch M (fuel_place a) = Some (enc_fuel fuel) ->
  fetch (memory u) p = Some (NativeKernelLinear.enc_prim op w s [x;y]) ->
  (op = Syntax.OQuot \/ op = Syntax.ORem) ->
  source i pi (sigma,Running c K (State M n)) es (tau,Running call L u) ->
  tau = sigma /\ exists saved, shown i tau own saved call L u /\
    physical i sigma own h c K factors es saved call L /\
    (whole own factors = true -> forall policy,
      NativeUnrBufferCalls.amissed i policy (sigma,Running c K (State M n))).
Proof.
  intros * Client Get Term Factors Ty Builder Fuel Prim Ops Path.
  exact (proj2 (selection_client_exact i pi sigma own h a index key frame t ty factors term single kind cur
    conversion result yes no cont ret M n K cl op w s x y factor fields fuel es tau k
    Client Get Term Factors Ty Builder Fuel Prim Ops Path)).
Qed.

(* Consume the successful branch of bound_to_selection. In particular
   the final premise supplied there now applies to a concrete client.
   Use the original type, factor and fuel reads from before bound. *)
Theorem selected_registration : forall i origin trace base sigma own held a b M f h g cs ix
    index key frame t ty factors kind cur conversion result yes no cont ret K H d
    cl op w s x y factor fuel es tau k cq A B method j gq tree dt pending,
  let c := select_code a index key frame t ty factors (at_cell b) (at_cell f) kind cur
    conversion result yes no cont ret in
  let v := enc_of_term (Syntax.Prim op w s [x;y]) in
  let area := Site (divisions_field a) cq A B method j in
  let p := prim_at (at_cell b) (generation cl) in
  let N := (S d,Cell 0 (VPtr (Some p))) :: H in
  let n := selector_clock (S d) op in let L := Automatic (S d) :: K in
  let call := division_entry a p k in let entry := (tau,Running call L (State N n)) in
  let selecting := (sigma,Running c K (State H (S d))) in
  NativeCxxLogic.below f M -> lookup a M = Some (Cell g (around h cs)) ->
  fetch M ty = Some (type_value w s) -> root ty <> a ->
  fetch M factors = Some (VVec (RClass C_Term) [factor]) -> root factors <> a ->
  fetch M (fuel_place a) = Some (enc_fuel fuel) ->
  (op = Syntax.OQuot \/ op = Syntax.ORem) ->
  completed a h ((f,Cell 1 (enc_expression [(ix,1%Z)] 0)) :: M) (S (S (S f))) (State H d) ->
  retained a tree pending b v H ->
  lookup b H = Some cl -> fetch N p = Some (NativeKernelLinear.enc_prim op w s [x;y]) ->
  source i (table_reply i base) selecting es entry ->
  (forall owner saved, client_at i (at_host i tau owner saved call L) entry ->
   exists gen, division_use i origin trace base tau owner saved N n L a p k fuel w s x y
       cq A B method j gq tree dt gen pending) ->
  client_at i (at_host i sigma own held c K) selecting ->
  tau = sigma /\ retained a tree pending b v N /\
  exists saved gen,
    client_at i (at_host i tau own saved call L) entry /\
    physical i sigma own held c K factors es saved call L /\
    (whole own factors = true -> forall pi, NativeUnrBufferCalls.amissed i pi selecting) /\
    (forall old prior, linked area old gq tree dt prior -> exists current, linked area saved gq tree dt current) /\
    division_use i origin trace base tau own saved N n L a p k fuel w s x y
       cq A B method j gq tree dt gen pending.
Proof.
  intros * Low Old Ty Apart Factors Other Fuel Ops End Keep Look Prim Path Use Client.
  pose proof (NativeCxxHeapLogic.lookup_cons_ne a f (Cell 1 (enc_expression [(ix,1%Z)] 0)) M
    (Nat.lt_neq _ _ (Low _ _ Old))) as Lookup. rewrite Old in Lookup.
  destruct (completed_view _ _ _ _ _ _ _ Lookup End) as (Away & _ & _ & Current & fields & New).
  cbn [memory] in Away, Current, New.
  assert (Preserve : forall q val, root q <> a -> fetch M q = Some val -> fetch H q = Some val).
  { intros q val Diff Read. rewrite Away by exact Diff.
    rewrite NativeCxxLogic.fetch_there; [exact Read|].
    exact (Nat.lt_neq _ _ (NativeCxxLogic.fetch_root _ _ _ _ Read Low)). }
  rewrite NativeCxxLogic.fetch_there in Current by exact (Nat.lt_neq _ _ (Low _ _ Old)).
  rewrite Fuel in Current.
  destruct (selection_client i (table_reply i base) sigma own held a index key frame t ty factors
    (at_cell b) (at_cell f) kind cur conversion result yes no cont ret H (S d) K
    cl op w s x y factor fields fuel es tau k Client Look (proj1 (proj2 Keep))
    (Preserve _ _ Other Factors) (Preserve _ _ Apart Ty) New Current Prim Ops Path)
    as (Same & saved & At & Walk & Faulted).
  destruct (Use own saved At) as (gen & Used).
  pose proof (retained_fresh _ _ _ _ _ _ _ (Cell 0 (VPtr (Some p)))
    (running_below _ _ _ _ _ _ _ _ Client) Keep) as Still.
  split; [exact Same|]. split; [exact Still|]. exists saved,gen.
  split; [exact At|]. split; [exact Walk|]. split; [exact Faulted|]. split; [|exact Used].
  intros old prior Link. eapply retained_link; [reflexivity|exact Link|exact Still|exact At].
Qed.

(* In particular, variable(type, monomial.factors) reads a subobject
   and always takes the ordinary physical walk. *)
Lemma member_selection : forall i sigma own h c K q field es saved call L,
  physical i sigma own h c K (NativeCxxValue.member q field) es saved call L ->
  host_walk (at_host i sigma own h c K) es (at_host i sigma own saved call L).
Proof.
  intros * Run. unfold physical, whole in Run.
  cbn [NativeCxxValue.member NativeCxxValue.path] in Run.
  destruct (NativeCxxValue.path q); rewrite andb_false_r in Run; exact Run.
Qed.
