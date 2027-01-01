(* The choice is made at the current client clock, before the first
   unit. The same schedule runs the arguments and the entire callee. *)
From Stdlib Require Import List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxOrderBridge
  NativeCxxSimpleCalls NativeCxxSemantics NativeKernelProgram NativeKernelCallSites
  NativeUnrTarget NativeUnrMachine NativeUnrRealize NativeUnrProgram NativeUnrRun
  NativeKernelSourceDispatch NativeSourceOctets KernelEntry NativeObligations
  NativeUnrScope NativeUnrHost NativeUnrAnswering NativeUnrBufferMachine NativeUnrBufferHost NativeUnrBufferEndpoint
  NativeUnrIntegrated NativeUnrIntegratedOrder.
From CppL Require NativeUnrParameterOrder NativeUnrDeferredOrders NativeUnrOrderSurvey
  NativeUnrSource NativeUnrLibrary NativeUnrMarks NativeUnrParameterCases NativeKernelImmediateExpression
  NativeUnrEveryPlatform NativeUnrArgumentPositions NativeUnrBufferSource NativeKernelRecursiveExits NativeCxxUnits.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.
Module L := NativeUnrLibrary.
Module T := NativeUnrSource.
Module D := NativeUnrParameterOrder.
Module O := NativeUnrDeferredOrders.
Module I := NativeKernelImmediateExpression.

Local Abbreviation actual E sc env es := (I.actual_operands (choosing_as E) sc env es).
Local Abbreviation linked_at E d env ls :=
  (NativeUnrProgram.linked E kernel_enter kernel_names kernel_global kernel_layout kernel_tables kernel_marks d env ls).
Local Abbreviation same E d :=
  (same_operands E kernel_enter kernel_names kernel_global kernel_layout kernel_tables kernel_marks d).
Definition roles sc ls es :=
  T.roles_in (T.drops_self ls) (T.rests kernel_names kernel_global kernel_layout kernel_tables sc ls)
    (T.eval kernel_names kernel_global kernel_layout kernel_tables kernel_marks sc ls) es.

(* No competing group with a deferred value initialization needs a
   move trial. Filter first, as the evaluator does at a lambda call. *)
Local Definition checked (x : site) :=
  forallb (plain_expr widest) (snd x) && short widest (snd x) &&
  forallb (fun args =>
    match args,modes_for (param_kinds kernel_tables) (fst x) args, table_lookup (fst x) kernel_functions with
    | _::_::_,None,Some f => parameter_tokens args [] &&
      (forallb (fun p => is_reference (par_type p)) (fn_params f) ||
       forallb keeps args || Nat.leb (NativeUnrOrderSurvey.concerned_of args) 1)
    | _,_,_ => true end) (retained (snd x)).

Local Lemma all_checked : forall method i es, In (i,es) (D.sites method) \/ In (i,es) parameter_calls ->
  checked (i,es) = true.
Proof.
  assert (All : forallb checked ((D.sites true ++ D.sites false) ++ parameter_calls) = true) by (vm_compute; reflexivity).
  intros method i es Site. apply (proj1 (forallb_forall _ _) All), in_or_app.
  destruct Site as [Here|Here]; [left; apply in_or_app; destruct method; auto|now right].
Qed.


Definition mark (method : bool) sc ls i es :=
  if method then None else T.conversion_code kernel_marks sc ls i es.
Definition dispatch (method : bool) sc ls i es c this :=
  if method then T.call_member c i this else
    T.call (NativeUnrMarks.variant (NativeUnrMarks.mk_limit kernel_marks) i
       (T.handed kernel_marks sc ls i es)).
Definition group (method : bool) sc ls i es modes :=
  match modes with
  | Some ms => T.machine_prepared kernel_layout kernel_marks (mark method sc ls i es) 0 ms (roles sc ls es)
  | None => roles sc ls es
  end.
Definition entry method sc ls i es c this modes :=
  T.parameter_units kernel_layout kernel_marks (mark method sc ls i es) modes
    (roles sc ls es) (dispatch method sc ls i es c this).

(* Use the actual command, with the original continuation and clock.
   ms is the full plan even if the command has no explicit plan. *)
Definition result_at method sc ls i es modes ms E env d c this s code :=
  let vs := group method sc ls i es modes in
  let C := kernel (choosing_as E) in
  let k := if method then call_member C c i this else C i in
  let us := actual E sc env es in
  let ws := prepared (value_unit (choosing_as E) kernel_layout) ms us in
  let o := in_any_order code ws k d (if L.interfere vs then State (memory s) (S (next s)) else s) in
  argument_units (choosing_as E) kernel_layout modes us k d s = o /\
  reaches E kernel_enter kernel_open o (entry method sc ls i es c this modes) s.

Local Definition agreement method sc ls i es modes ms :=
  let vs := group method sc ls i es modes in
  forall E env d, linked_at E d env ls -> forall c this s code,
  (L.interfere vs = true -> turn E (next s) = code) ->
  result_at method sc ls i es modes ms E env d c this s code.

Local Lemma names : forall E env d ls, linked_at E d env ls -> forall es,
  D.source_args ls es = filter (fun e => negb (drops_self env e)) es.
Proof.
  intros * Names es. apply filter_ext_in. intros e _. now rewrite (linked_drops _ _ _ _ _ _ _ _ _ _ e Names).
Qed.

Local Lemma matching : forall sc ls i es E env d, checked (i,es) = true -> linked_at E d env ls ->
  same E d (actual E sc env es) (roles sc ls es) /\ List.length (actual E sc env es) <= widest.
Proof.
  intros * Good Names. unfold checked in Good. apply andb_true_iff in Good as [G _].
  apply andb_true_iff in G as [Plain Short]. cbn [snd] in Plain,Short.
  assert (Two : 2 <= widest) by (unfold widest; lia).
  split; [|exact (roles_short widest Two _ _ _ Short)].
  apply (roles_realized E (choosing_as E) widest kernel_enter kernel_names kernel_global kernel_layout
    kernel_tables kernel_marks d (kernel (choosing_as E)) es sc env ls); [|exact Plain|exact Names].
  apply Forall_forall. intros e _ Ready sc' env' ls' Link.
  exact (evaluation_realized E (choosing_as E) (answers_alike E) widest Two (tries_none E)
    (orders_alike E) kernel_enter kernel_names kernel_global kernel_layout kernel_tables kernel_marks d
    (kernel (choosing_as E)) (kernel_entered E d d) kernel_marked kernel_tabled e sc' env' ls' Ready Link).
Qed.

Local Lemma no_trial : forall sc ls i es f,
  let args := D.source_args ls es in
  checked (i,es) = true -> table_lookup i kernel_functions = Some f ->
  2 <= List.length args -> modes_for (param_kinds kernel_tables) i args = None ->
  (forallb (fun p => is_reference (par_type p)) (fn_params f) = false \/ forallb keeps args = true) ->
  parameter_tokens args [] = true /\
  (L.interfere (roles sc ls es) = true -> existsb L.spends (roles sc ls es) = false).
Proof.
  intros * Good Look Many Modes Value. unfold checked in Good. apply andb_true_iff in Good as [_ All].
  pose proof (proj1 (forallb_forall _ _) All _ (D.possible_args ls es)) as P.
  cbv beta in P. cbn [fst snd] in P. fold args in P.
  unfold roles. rewrite NativeUnrArgumentPositions.roles_filter. fold (D.source_args ls es). fold args.
  assert (Q : parameter_tokens args [] &&
      (forallb keeps args || Nat.leb (NativeUnrOrderSurvey.concerned_of args) 1) = true).
  { destruct args as [|a [|b rest]]; cbn [List.length] in Many; try lia.
    cbv iota in P. rewrite Modes, Look in P. destruct Value as [Value|Kept].
    - rewrite Value in P. exact P.
    - rewrite Kept, orb_true_l, andb_true_r. exact (proj1 (proj1 (andb_true_iff _ _) P)). }
  clear - Q. apply andb_true_iff in Q as [Tokens Either]. split; [exact Tokens|].
  revert Either. generalize args. intros xs U. apply orb_true_iff in U as [Kept|Small].
  - intros _. clear - Kept. induction xs as [|x xs IH]; [reflexivity|].
    apply andb_true_iff in Kept as [One Rest]. unfold keeps in One.
    cbn [map T.operand_of L.spends existsb]. destruct (moved_names x); [apply IH; exact Rest|discriminate].
  - unfold L.interfere. match goal with |- context [L.concerned ?ys] =>
      assert (Count : L.concerned ys = NativeUnrOrderSurvey.concerned_of xs) end.
    { clear - xs. induction xs as [|e xs IH]; [reflexivity|].
      unfold NativeUnrOrderSurvey.concerned_of in *. cbn [map T.operand_of L.concerned L.kind filter].
      rewrite IH. destruct (role_of e); reflexivity. }
    rewrite Count. apply Nat.leb_le in Small. destruct (NativeUnrOrderSurvey.concerned_of xs) as [|[|n]]; try discriminate; lia.
Qed.

Local Lemma planned : forall method sc ls i es ms,
  In (i,es) parameter_calls ->
  modes_for (param_kinds kernel_tables) i (D.source_args ls es) = Some ms ->
  agreement method sc ls i es (Some ms) ms.
Proof.
  intros method sc ls i es ms Site Modes. cbv beta delta [agreement]. intros vs E env d Link c this s code Pick.
  cbv beta delta [result_at]. intros units C k us ws o. unfold units in o. fold vs in o.
  rewrite (names _ _ _ _ Link) in Modes.
  destruct (matching sc ls i es E env d (all_checked method _ _ (or_intror Site)) Link) as [Match _].
  pose proof (same_prepared E (choosing_as E) (answers_alike E) kernel_enter kernel_names
    kernel_global kernel_layout kernel_tables kernel_marks d kernel_marked (mark method sc ls i es)
    0 ms _ _ Match) as Units.
  assert (Clash : interfere ws = L.interfere vs) by exact (same_interfere _ _ _ _ _ _ _ _ _ _ Units).
  destruct (chosen_arranged rv code ws) as (order & run & Plan & Run).
  pose proof (proj2 (NativeUnrParameterCases.kernel_argument_orders E sc env i es ms
    Site Modes order run Plan) code Run d s ltac:(intros H; apply Pick; rewrite <- Clash; exact H) ls Link) as Replay.
  unfold o. rewrite <- Clash, Run. change (let result := run k d (begun ws s) in
    argument_units (choosing_as E) kernel_layout (Some ms) us k d s = result /\
    reaches E kernel_enter kernel_open result (entry method sc ls i es c this (Some ms)) s).
  unfold k. destruct method; [exact (proj2 Replay c this)|exact (proj1 Replay)].
Qed.

(* A fallback call uses the original operands. It suffices to prove
   that settling each argument at its turn gives the same call. *)
Local Lemma unplanned : forall (method : bool) sc ls i es ms,
  checked (i,es) = true ->
  parameter_tokens (D.source_args ls es) [] = true ->
  (L.interfere (roles sc ls es) = true -> existsb L.spends (roles sc ls es) = false) ->
  (forall E env d, linked_at E d env ls -> forall c this code s,
    let us := actual E sc env es in
    let C := kernel (choosing_as E) in
    let k := if method then call_member C c i this else C i in
    in_any_order code (prepared (value_unit (choosing_as E) kernel_layout) ms us) k d s =
    in_any_order code us k d s) ->
  agreement method sc ls i es None ms.
Proof.
  intros method sc ls i es ms Good Tokens Free Early. set (args := D.source_args ls es).
  cbv beta delta [agreement]. intros vs E env d Link c this s code Pick.
  cbv beta delta [result_at]. intros units C k us ws o. unfold units in o. fold vs in o.
  destruct (matching sc ls i es E env d Good Link) as [Match Few].
  assert (Clash : interfere us = L.interfere vs) by exact (same_interfere _ _ _ _ _ _ _ _ _ _ Match).
  assert (Kept : args = filter (fun e => negb (drops_self env e)) es) by exact (names _ _ _ _ Link es).
  assert (Eager : o = in_any_order code us k d (begun us s)).
  { unfold o, ws, begun. rewrite Clash. exact (Early E env d Link c this code _). }
  assert (Replay : argument_units (choosing_as E) kernel_layout None us k d s = o).
  { rewrite Eager. unfold argument_units, operands, begun.
    destruct (chosen_arranged rv code us) as (order & run & Plan & Run).
    destruct (interfere us) eqn:Int.
    - assert (Active : L.interfere vs = true) by exact (eq_sym Clash).
      assert (No : free false us = true).
      { apply free_unspent. exact (proj2 (proj2 (proj2 (same_concerned _ _ _ _ _ _ _ _ _ _ Match))) (Free Active)). }
      unfold among. rewrite No. cbv beta.
      transitivity (in_any_order code us (spread us k) d (State (memory s) (S (next s)))).
      + unfold in_any_order. rewrite (orders_alike _ _ _ _ _ Few), (Pick Active). reflexivity.
      + rewrite !Run. apply (arranged_lengths _ _ _ _ Plan). intros rs t Len.
        now rewrite (spread_over _ _ _ _ (eq_sym Len)).
    - rewrite Run. fold args in Tokens. rewrite Kept in Tokens.
      pose proof (quiet_parameters kernel_names kernel_global kernel_layout (choosing_as E) kernel_tables
        C sc env rv es [] Tokens Int order run Plan k d s) as Quiet.
      rewrite argument_units_order in Quiet. cbn [prepared] in Quiet.
      unfold us, I.actual_operands in Int. unfold C in Quiet.
      rewrite Int in Quiet. exact (eq_sym Quiet). }
  split; [exact Replay|]. rewrite <- Replay.
  apply (corresponding_units E (choosing_as E) (answers_alike E) widest ltac:(unfold widest; lia)
    (tries_none E) (orders_alike E) kernel_enter kernel_names kernel_global kernel_layout kernel_tables
    kernel_marks d kernel_marked rv (mark method sc ls i es) None us _ Match Few k
    (dispatch method sc ls i es c this)).
  unfold k, dispatch. destruct method.
  - apply (realizes_call_member E kernel_enter kernel_names kernel_global kernel_layout
      kernel_tables kernel_marks d C (kernel_entered E d d)).
  - apply (kernel_entered E d d).
Qed.

Local Lemma deferred : forall method sc ls i es,
  In (i,es) (D.sites method) ->
  let args := D.source_args ls es in
  2 <= List.length args ->
  modes_for (param_kinds kernel_tables) i args = None ->
  exists f, table_lookup i kernel_functions = Some f /\ method = D.member f /\
    ((forall p, In p (fn_params f) -> is_reference (par_type p) = true) \/
     (kernel_function i = Some f /\
      (L.interfere (roles sc ls es) = true -> existsb L.spends (roles sc ls es) = false) /\
      agreement method sc ls i es None (O.plan f args))).
Proof.
  intros method sc ls i es Site args Many Modes.
  destruct (D.dispatch_shape _ _ _ _ Site Many Modes) as (f & Look & Form & Case).
  exists f. split; [exact Look|]. split; [exact Form|].
  destruct Case as [Found|[_ Refs]]; [|now left].
  destruct (forallb (fun p => is_reference (par_type p)) (fn_params f)) eqn:Value.
  { left. exact (proj1 (forallb_forall _ _) Value). }
  pose proof (all_checked method _ _ (or_introl Site)) as Good.
  destruct (no_trial sc ls i es f Good Look Many Modes (or_introl Value)) as [Tokens Free].
  right. split; [exact Found|]. split; [exact Free|].
  apply (unplanned _ _ _ _ _ _ Good Tokens Free).
  intros E env d Link c this code s. rewrite I.retained_roles, <- (names _ _ _ _ Link). rewrite Form.
  exact (O.same_call f args (choosing_as E) sc env i Found Many Modes code c this d s).
Qed.

Local Abbreviation launch i sigma pi := (Calling point i sigma pi).
Local Abbreviation client_view := (NativeUnrBufferMachine.view NativeUnrBufferSource.kernel_anatomy).

(* Every schedule starts at the same reached argument group. Its label
   supplies the platform for the full execution, including later calls. *)
Definition scheduled method sc ls i es modes ms :=
  let vs := group method sc ls i es modes in
  let asks := L.interfere vs in
  forall prior a sigma pi events E rho K own h c this ret,
  let k := dispatch method sc ls i es c this in
  let cmd := entry method sc ls i es c this modes ret in
  start (integrated prior) source_octets (symbol a) (launch a sigma pi) ->
  NativeUnrTarget.path (integrated prior) (launch a sigma pi) events
    (Within point (E,(rho,PRunning cmd K own h))) ->
  forall code,
  let t := fun n => if asks && Nat.eqb n (next (client h)) then code else turn (environment a) n in
  let j := ordered_call a t in
  exists init label, let s := launch j init label in
    let invocation := NativeUnrEveryPlatform.answered j label in
    let F := environment invocation in
    start (integrated prior) source_octets (symbol a) s /\
    completes (integrated prior) invocation s /\
    NativeUnrTarget.path (integrated prior) s (if asks then events ++ [Tick] else events)
      (Within point (turning E t,(rho,PRunning
        (if asks then L.in_any_order code vs k ret else L.in_turn vs k ret)
        K own (if asks then ticked h else h)))) /\
    (asks = true -> turn F (next (client h)) = code) /\
    forall env d, linked_at F d env ls ->
      result_at method sc ls i es modes ms F env d c this (client_view own h) code.

Local Lemma schedule_units : forall method sc ls i es modes ms,
  (modes = None -> L.interfere (roles sc ls es) = true -> existsb L.spends (roles sc ls es) = false) ->
  agreement method sc ls i es modes ms -> scheduled method sc ls i es modes ms.
Proof.
  intros method sc ls i es modes ms Free Agree.
  cbv beta delta [scheduled].
  intros vs asks prior a sigma pi events E rho K own h c this ret k cmd Begin Path code t j.
  assert (Shape : cmd = if asks then Choose (fun n => L.in_any_order n vs k ret)
    else L.in_turn vs k ret).
  { unfold cmd, entry, asks, vs, k. destruct modes as [ms'|]; cbn [T.parameter_units group].
    - destruct (L.interfere (T.machine_prepared kernel_layout kernel_marks
        (mark method sc ls i es) 0 ms' (roles sc ls es))); reflexivity.
    - unfold L.operands. destruct (L.interfere (roles sc ls es)); [rewrite (Free eq_refl eq_refl)|]; reflexivity. }
  destruct (reschedule prior _ _ _ _ _ _ _ _ _ _ Begin Path t rho
    ltac:(intros n Lt; unfold t; rewrite (proj2 (Nat.eqb_neq _ _) (Nat.lt_neq _ _ Lt)), andb_false_r; reflexivity))
    as (init & label & Start & Done & At & Reply & Step).
  exists init, label. cbv zeta.
  split; [exact Start|]. split; [exact Done|].
  assert (Run : asks = true ->
    stepP (turning E t,(rho,PRunning cmd K own h)) =
    Some (Tick,(turning E t,(rho,PRunning (L.in_any_order code vs k ret) K own (ticked h))))).
  { intros Active. rewrite Shape, Active.
    assert (Turn : turn (turning E t) (next (client h)) = code).
    { change (t (next (client h)) = code). unfold t. now rewrite Active, Nat.eqb_refl. }
    unfold stepP, advance, ppace. cbn [fst snd pstep pperform]. now rewrite Turn. }
  split.
  - destruct asks eqn:Active; [apply Step; apply Run; reflexivity|].
    rewrite Shape in At. exact At.
  - assert (Turn : asks = true ->
      turn (environment (NativeUnrEveryPlatform.answered j label)) (next (client h)) = code).
    { intros Active. rewrite NativeUnrEveryPlatform.answered_environment.
      pose proof (Reply _ _ (Run Active) (Nat.lt_succ_diag_r _)) as R.
      change (B.clock (turning E t,(rho,PRunning cmd K own h))) with (next (client h)) in R.
      rewrite Shape, Active in R.
      cbn [NativeUnrPlatforms.replying turn]. rewrite R.
      change (t (next (client h)) = code). unfold t. now rewrite Active, Nat.eqb_refl. }
    split; [exact Turn|]. intros env d Link. exact (Agree _ env d Link c this (client_view own h) code Turn).
Qed.

Definition reference_mode (m : NativeCxxUnits.taking) : bool :=
  match m with NativeCxxUnits.ByReference => true | _ => false end.

(* Pair addresses by argument position, even when two expressions are
   identical. The equality covers every prefix and every exceptional exit. *)
Local Lemma reference_order : forall E ms us code (k : list rv -> exec rv) d s,
  forallb reference_mode ms = true ->
  in_any_order code (prepared (value_unit E kernel_layout) ms us) k d s =
  in_any_order code us k d s.
Proof.
  intros E ms us code k d s Refs.
  set (R := fun (x y : nat * operand) =>
    fst x = fst y /\ forall t h, act (snd x) t h = act (snd y) t h).
  assert (Slots : forall xs j plan, forallb reference_mode plan = true ->
    Forall2 R (indexed j (prepared (value_unit E kernel_layout) plan xs)) (indexed j xs)).
  { induction xs as [|u xs IH]; intros j [|m plan] Good; cbn [indexed prepared]; constructor.
    - split; reflexivity.
    - exact (IH _ [] eq_refl).
    - apply andb_true_iff in Good as [Ref _]. destruct m; try discriminate.
      split; [reflexivity|intros t h; symmetry; apply NativeKernelRecursiveExits.reference_action].
    - apply andb_true_iff in Good as [_ Rest]. now apply IH. }
  pose proof (NativeUnrProgram.same_ordered _ _ _ (List.length us) code _ _
    (Slots us 0 ms Refs)) as Pairs.
  assert (Run : forall xs ys, Forall2 R xs ys -> forall got (cont : list (nat * rv) -> exec rv) t h,
    each xs got cont t h = each ys got cont t h).
  { intros xs ys Same. induction Same as [|[i x] [j y] xs ys [Eq Act] Same IH];
      intros got cont t h; [reflexivity|].
    cbn [fst snd] in Eq, Act. subst i. cbn [each]. unfold chain at 1 2. rewrite Act.
    destruct (act y t h) as [[]|]; try reflexivity. apply IH. }
  unfold in_any_order. rewrite prepared_length. exact (Run _ _ Pairs [] _ d s).
Qed.

Theorem reference_schedule : forall method sc ls i es f,
  let args := D.source_args ls es in
  In (i,es) (D.sites method) -> table_lookup i kernel_functions = Some f ->
  2 <= List.length args -> modes_for (param_kinds kernel_tables) i args = None ->
  forallb keeps args = true -> forallb reference_mode (O.plan f args) = true ->
  scheduled method sc ls i es None (O.plan f args).
Proof.
  intros method sc ls i es f args Site Look Many Modes Kept Refs.
  pose proof (all_checked method _ _ (or_introl Site)) as Good.
  destruct (no_trial sc ls i es f Good Look Many Modes (or_intror Kept)) as [Tokens Free].
  apply schedule_units; [intros _; exact Free|].
  apply (unplanned _ _ _ _ _ _ Good Tokens Free). intros E env d Link c this code s.
  exact (reference_order _ _ _ _ _ _ _ Refs).
Qed.

Theorem parameter_orders : forall method sc ls i es,
  let args := D.source_args ls es in
  let modes := modes_for (param_kinds kernel_tables) i args in
  match modes with
  | Some ms => In (i,es) parameter_calls -> scheduled method sc ls i es modes ms
  | None => In (i,es) (D.sites method) -> 2 <= List.length args ->
      exists f, table_lookup i kernel_functions = Some f /\ method = D.member f /\
        ((forall p, In p (fn_params f) -> is_reference (par_type p) = true) \/
         (kernel_function i = Some f /\ scheduled method sc ls i es modes (O.plan f args)))
  end.
Proof.
  intros method sc ls i es args. cbv zeta. destruct (modes_for _ _ _) as [ms|] eqn:Modes.
  - intros Site. apply schedule_units; [discriminate|exact (planned method sc ls i es ms Site Modes)].
  - intros Site Many.
    destruct (deferred method sc ls i es Site Many Modes) as (f & Look & Form & Case).
    exists f. split; [exact Look|]. split; [exact Form|].
    destruct Case as [Refs|(Found & Free & Agree)]; [now left|].
    right. split; [exact Found|]. apply schedule_units; [intros _; exact Free|exact Agree].
Qed.
