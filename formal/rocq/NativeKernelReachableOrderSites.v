(* The recursive premise calls of check_under as they are met during a
   run. A site records its environment, the heap, the freshness bound and
   the exact operand group. No result of the source call is assumed.

   No operand of such a group is moved from. The machine therefore moves
   the counter on once and then evaluates the operands in the order the
   platform chooses, so each argument order is compared from the counter
   after the site's. *)
From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder.
From CppL Require Import NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxEquations
  NativeCxxSimpleCalls NativeKernelProgram NativeKernelEntryOrder NativeKernelCallSites
  NativeKernelRecursivePremiseSites NativeKernelPremiseArguments NativeKernelRecursiveExits
  NativeKernelDirectDepths NativeKernelFloatFactoryResults NativeKernelDirectReplay.
From CppL Require Import NativeKernelRelativeOrder NativeKernelPremiseHeap.
From CppL Require NativeCxxProgramDepth NativeCxxOrderBridge NativeKernelPremiseTrials
  NativeKernelVariableOrder NativeCxxQuietOrder.
From CppL Require Import NativeKernelGuardOrder NativeKernelConditionalReturn NativeKernelIndexFrame.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition premise_site E f env kd M n (us : list operand) (k : list rv -> exec rv) :=
  In (recursive_id,f) kernel_functions /\
  In (recursive_id,premise_args kd) (premise_sites recursive_id f) /\
  us = entry_roles E (kernel E) f env (premise_args kd) /\
  k = spread us (kernel E recursive_id) /\ interfere us = true /\
  check_setup env M kd /\ below n M /\ valid_environment E env.

Definition premise_reached E us k (s : state) :=
  exists f env kd M n, s = State M n /\ premise_site E f env kd M n us k.

Lemma premise_kind_unique : forall a b, premise_args a = premise_args b -> a = b.
Proof. intros [] []; intros Eq; try reflexivity; discriminate Eq. Qed.

Theorem site_recorded : forall E f env kd M n us k,
  premise_site E f env kd M n us k ->
  recorded_site recursive_id f recursive_id (premise_args kd) env (State M n) /\
  below n M /\ valid_environment E env.
Proof.
  intros * (_ & Site & _ & _ & _ & Setup & Fresh & Good). split;[|now split].
  do 15 left. right. split;[exact Site|]. exists kd. now split.
Qed.

Theorem raw_site_source : forall E f env kd M n us k,
  premise_site E f env kd M n us k ->
  among E false us k = raw_row_source E f env recursive_id (premise_args kd).
Proof.
  intros * (_ & _ & Roles & Next & Clash & _).
  change (raw_row_source E f env recursive_id (premise_args kd)) with
    (operands E false (entry_roles E (kernel E) f env (premise_args kd)) (kernel E recursive_id)).
  rewrite <- Roles. unfold operands. rewrite Clash. now subst k.
Qed.

(* No operand of a premise call is moved from: the machine takes its
   operands in the order the platform chooses. *)
Theorem site_free : forall E f env kd M n us k,
  premise_site E f env kd M n us k -> free false us = true.
Proof.
  intros * (_ & _ & Roles & _ & _ & Setup & _).
  destruct (NativeKernelPremiseTrials.check_no_moves E (scope_of f) env M kd Setup) as [Clean _].
  rewrite Roles. exact (proj2 (NativeCxxOrderBridge.free_unspent _) Clean).
Qed.

Theorem arranged_spread : forall A us order (run : evaluation A), arranged A us order run ->
  forall (k : list rv -> exec A) d s, run (spread us k) d s = run k d s.
Proof.
  intros A us order run Plan k d s.
  apply (NativeCxxOrderBridge.arranged_lengths A us order run Plan).
  intros rs t Len. rewrite (spread_applies _ _ _ _ (eq_sym Len)). reflexivity.
Qed.

(* Compare the same argument positions at the same fuel. Only states
   reached between two successful initializations must satisfy P. *)
Local Lemma chosen_slots : forall A (P : state -> Prop) us vs,
  Forall2 (fun u v => forall d s, P s -> act u d s = act v d s) us vs ->
  Forall (maintains P) us -> forall code (k : list rv -> exec A) d s, P s ->
  in_any_order code us (spread us k) d s = in_any_order code vs (spread vs k) d s.
Proof.
  intros A P us vs Related Keep code k d s Live.
  assert (Clean : forall xs, in_any_order code xs (spread xs k) d s =
    NativeCxxOrderBridge.chosen_run (length xs) code xs k d s).
  { intros xs. rewrite NativeCxxOrderBridge.in_any_order_run.
    destruct (NativeCxxOrderBridge.chosen_arranged_run A (length xs) code xs eq_refl) as [order Plan].
    exact (arranged_spread _ _ _ _ Plan k d s). }
  rewrite !Clean, (Forall2_length Related).
  assert (Both : Forall2 (fun u v => maintains P u /\
    forall j t, P t -> act u j t = act v j t) us vs).
  { clear Clean. induction Related; constructor. all: apply Forall_cons_iff in Keep as [Head Tail].
    - now split.
    - now apply IHRelated. }
  clear Clean Related Keep. generalize (length vs) as m.
  intros m. revert code us vs Both k s Live. induction m as [|m IH]; intros code us vs Both k s Live.
  - reflexivity.
  - rewrite !NativeCxxOrderBridge.chosen_step.
    pose proof (NativeCxxProgramDepth.same_taken_out _ _ _ _ Both (code mod S m)) as Slots.
    destruct (taken_out _ us) as [[u l]|], (taken_out _ vs) as [[v r]|]; try contradiction; [|reflexivity].
    destruct Slots as [[Hold Same] Rest]. cbv beta. unfold chain at 1 2. rewrite <- (Same d s Live).
    destruct (act u d s) as [[q x| | |]|] eqn:Step; try reflexivity.
    exact (IH _ _ _ Rest _ _ (Hold d s q x Live Step)).
Qed.

Theorem site_source_exact : forall E f env kd M n us k,
  premise_site E f env kd M n us k -> forall d,
  among E false us k d (State M n) =
    row_source E f env recursive_id (premise_args kd) d (State M n).
Proof.
  intros * Site d. pose proof (site_free _ _ _ _ _ _ _ _ Site) as Free.
  destruct Site as (_ & _ & Roles & Next & Clash & Setup & Fresh & _).
  destruct (check_units E (scope_of f) env M kd Setup) as (Clean & Same & Related & Call).
  destruct (check_arguments E (scope_of f) env M kd Setup) as [Keep _].
  subst k. rewrite Roles in Free, Clash |- *.
  change (row_source E f env recursive_id (premise_args kd)) with
    (recursive_source E (scope_of f) env recursive_id (premise_args kd)).
  rewrite Call. unfold operands. rewrite Same.
  change (entry_roles E (kernel E) f env (premise_args kd)) with
    (NativeKernelVariableOrder.fact_args E (scope_of f) env (premise_args kd)) in Free,Clash |- *.
  rewrite Clash. unfold among. rewrite Free, (proj2 (NativeCxxOrderBridge.free_unspent _) Clean).
  exact (chosen_slots _ _ _ _ Related Keep (turn E n) (kernel E recursive_id) d (State M (S n))
    (conj eq_refl (below_later _ _ _ Fresh (Nat.le_succ_diag_r n)))).
Qed.

Theorem site_source : forall E f env kd M n us k,
  premise_site E f env kd M n us k ->
  same_tail (State M n) (among E false us k) (row_source E f env recursive_id (premise_args kd)).
Proof.
  intros * Site. exists 0. intros d _. now apply (site_source_exact _ _ _ _ _ _ _ _ Site).
Qed.

(* A real call either retains the operand interface or runs initialization
   units.  Once a unit order is chosen, replay is exact even when a unit
   raises.  The schedule code belongs to the entire argument group. *)
Theorem direct_initialization : forall E f env i es,
  match modes_for (param_kinds kernel_tables) i (filter (fun e => negb (drops_self env e)) es) with
  | None => row_source E f env i es = raw_row_source E f env i es
  | Some ms =>
    let ws := prepared (value_unit E kernel_layout) ms (entry_roles E (kernel E) f env es) in
    (forall s, exists order run, arranged rv ws order run /\
       forall d, row_source E f env i es d s =
         run (kernel E i) d (NativeCxxOrderBridge.begun ws s)) /\
    (forall order, Permutation order ws ->
       (exists run, arranged rv ws order run) /\
       forall run, arranged rv ws order run -> exists code,
         (forall d s, in_any_order code ws (spread ws (kernel E i)) d s = run (kernel E i) d s) /\
         (forall d s, interfere ws = true -> turn E (next s) = code ->
           row_source E f env i es d s = run (kernel E i) d (NativeCxxOrderBridge.begun ws s)) /\
         (forall d s t v, interfere ws = false ->
           (run (kernel E i) d s = Some (Returned t v) <->
            row_source E f env i es d s = Some (Returned t v))))
  end.
Proof.
  intros *.
  change (row_source E f env i es) with
    (argument_units E kernel_layout
      (modes_for (param_kinds kernel_tables) i (filter (fun e => negb (drops_self env e)) es))
      (entry_roles E (kernel E) f env es) (kernel E i)).
  destruct (modes_for _ _ _) as [ms|]; [|reflexivity].
  rewrite argument_units_order. cbv zeta.
  set (ws := prepared (value_unit E kernel_layout) ms (entry_roles E (kernel E) f env es)).
  unfold NativeCxxOrderBridge.begun. split.
  - intros s. destruct (interfere ws).
    + destruct (NativeCxxOrderBridge.chosen_arranged rv (turn E (next s)) ws)
        as (order & run & Plan & Eq).
      exists order,run. split; [exact Plan|]. intros. rewrite Eq. apply (arranged_spread _ _ _ _ Plan).
    + exists ws,(in_turn false ws). split; [apply source_order|intros;reflexivity].
  - intros order Perm. split;[now apply every_order|]. intros run Plan.
    destruct (NativeCxxOrderBridge.arranged_chosen _ _ _ _ Plan) as [code Eq].
    exists code. split.
    + intros. rewrite Eq. apply (arranged_spread _ _ _ _ Plan).
    + split.
      * intros d s Clash Pick. rewrite Clash. cbv beta. rewrite Pick, Eq. apply (arranged_spread _ _ _ _ Plan).
      * intros d s t v Quiet.
        pose proof (NativeCxxQuietOrder.prepared_return kernel_names kernel_global kernel_layout
          E kernel_tables (kernel E) rv (scope_of f) env es ms Quiet order run Plan (kernel E i) d s t v) as Result.
        rewrite argument_units_order in Result. exact Result.
Qed.

(* Every outcome of the source call, including an exception or an
   undefined step, is the outcome of each argument order begun where the
   machine begins the group, and conversely. *)
Theorem premise_row_orders : forall E f env kd M n us k,
  premise_site E f env kd M n us k ->
  forall order run, arranged rv us order run ->
  forall o, ends (row_source E f env recursive_id (premise_args kd)) (State M n) o <-> ends (run k) (State M (S n)) o.
Proof.
  intros * Site order run Plan o.
  pose proof (site_free _ _ _ _ _ _ _ _ Site) as Free.
  destruct Site as (Owner & Member & Roles & Next & Clash & Setup & Fresh & _).
  assert (Each : forall j, premise_args kd = premise_args j -> check_setup env M j).
  { intros j Eq. now rewrite <- (premise_kind_unique _ _ Eq). }
  subst us k.
  pose proof (premise_site_exits recursive_id f recursive_id (premise_args kd) E env M n
    Owner Member Each Fresh order run Plan (arrangement_permutation _ _ _ _ Plan) o) as Exits.
  cbv zeta in Exits. rewrite Free in Exits. unfold NativeCxxOrderBridge.begun in Exits.
  rewrite Clash in Exits.
  split.
  - intros Source. destruct (proj1 Exits Source) as [h Done]. exists h. intros d Ge.
    rewrite (arranged_spread _ _ _ _ Plan). now apply Done.
  - intros [h Done]. apply (proj2 Exits). exists h. intros d Ge.
    rewrite <- (arranged_spread _ _ _ _ Plan). now apply Done.
Qed.

Theorem site_orders : forall E f env kd M n us k,
  premise_site E f env kd M n us k ->
  forall order run, arranged rv us order run ->
  forall o, ends (among E false us k) (State M n) o <-> ends (run k) (State M (S n)) o.
Proof.
  intros * Site order run Plan o. rewrite (same_tail_ends _ _ _ _ (site_source _ _ _ _ _ _ _ _ Site)).
  exact (premise_row_orders _ _ _ _ _ _ _ _ Site order run Plan o).
Qed.

Theorem framed_source_return : forall id f i es,
  In (id,f) kernel_functions -> In (i,es) (covered_body id f) ->
  forall E env M M' n t v, extends M M' -> below n M' ->
  (In (i,es) (proved_calls f) \/ framed_bindings M env id) ->
  ends (row_source E f env i es) (State M' n) (Returned t v) ->
  match modes_for (param_kinds kernel_tables) i (filter (fun e => negb (drops_self env e)) es) with
  | Some ms =>
    let ws := prepared (value_unit E kernel_layout) ms (entry_roles E (kernel E) f env es) in
    (exists order run, arranged rv ws order run /\
      ends (run (kernel E i)) (NativeCxxOrderBridge.begun ws (State M' n)) (Returned t v)) /\
    (interfere ws = false -> forall order run, arranged rv ws order run ->
      ends (run (kernel E i)) (State M' n) (Returned t v))
  | None =>
    let us := entry_roles E (kernel E) f env es in
    forall order, Permutation order us ->
      (exists run, arranged rv us order run) /\
      forall run, arranged rv us order run -> ends (run (kernel E i))
        (if free false us then NativeCxxOrderBridge.begun us (State M' n) else State M' n) (Returned t v)
  end.
Proof.
  intros * Member Site E env M M' n t v Ext B Ready Done.
  pose proof (direct_initialization E f env i es) as Init.
  destruct (modes_for _ _ _) as [ms|].
  - split.
    + destruct (proj1 Init (State M' n)) as (order & run & Plan & Eq).
      exists order,run. split; [exact Plan|].
      destruct Done as [j Done]. exists j. intros d Bound. rewrite <- Eq. now apply Done.
    + intros Quiet order run Plan.
      destruct (proj2 (proj2 Init order (arrangement_permutation _ _ _ _ Plan)) run Plan)
        as (code & _ & _ & Exact).
      destruct Done as [j Done]. exists j. intros d Bound.
      apply (proj2 (Exact d (State M' n) t v Quiet)). now apply Done.
  - rewrite Init in Done.
    exact (NativeKernelIndexFrame.framed_return _ _ _ _ Member Site E env M M' n t v Ext B Ready Done).
Qed.

Theorem site_two_runs : forall E f env kd M n us k,
  premise_site E f env kd M n us k ->
  forall order a other b, arranged rv us order a -> arranged rv us other b ->
  forall o, ends (a k) (State M (S n)) o <-> ends (b k) (State M (S n)) o.
Proof.
  intros * Site order a other b Left Right o.
  pose proof (site_orders _ _ _ _ _ _ _ _ Site order a Left o) as One.
  pose proof (site_orders _ _ _ _ _ _ _ _ Site other b Right o) as Two.
  split; intros Run.
  - exact (proj1 Two (proj2 One Run)).
  - exact (proj1 One (proj2 Two Run)).
Qed.
