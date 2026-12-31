(* In check_under the two arguments of Proposition::implication each
   initialize a Proposition by copy. Run both units in the platform's
   order, including the read of the Box, the copy, and its failure.
   The continuation enters the real callee on the two initialized values. *)
From Stdlib Require Import List String Bool Arith ZArith Lia Permutation.
From CppL Require Import Syntax NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxSemantics
  NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelProgram NativeKernelInterface
  NativeKernelLogic NativeKernelBoxes NativeKernelFactSteps
  NativeKernelCallSites NativeUnrTarget NativeUnrMachine NativeUnrPlatforms NativeUnrRealize NativeUnrProgram NativeUnrRun.
From CppL Require NativeCxxUnits NativeCxxUnitRules NativeCxxOrderBridge NativeUnrLibrary NativeUnrSource.
From CppL Require NativeCxxSimpleCalls NativeUnrMarks.
Module U := NativeCxxUnits.
Module L := NativeUnrLibrary.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition implication := prop_header "Proposition::implication" 0.
Definition side_name (rhs : bool) := if rhs then "right" else "left".
Definition disjunction_side rhs := EUn UDeref (EArrow (EId "disjunction" []) (side_name rhs)).
Definition choices rhs := [disjunction_side rhs; EId "proposition" []].

(* The two calls of check_under that pass two lvalues to implication. *)
Theorem from_disjunction :
  option_map fn_params (kernel_function implication) =
    Some [Param (TyName "Proposition" []) "premise"; Param (TyName "Proposition" []) "conclusion"] /\
  match kernel_function 321%positive with
  | Some f => skipn 2 (filter (fun z => Pos.eqb (fst z) implication) (body_sites f)) =
      [(implication, choices false); (implication, choices true)]
  | None => False
  end.
Proof. vm_compute. split; reflexivity. Qed.

Definition proposition_argument E sc env e :=
  U.unit_of E kernel_layout
    (operand_of kernel_names kernel_global kernel_tables sc env e
       (eval kernel_names kernel_global kernel_layout E kernel_tables (kernel E) sc env e))
    (U.ByValue (RClass C_Proposition)).
Definition arguments E sc env rhs := map (proposition_argument E sc env) (choices rhs).

Lemma reads_prop : forall E M n q P (Q : state -> rv -> Prop) (X : state -> exception_kind -> Prop),
  fetch M q = Some (enc_of_prop P) -> prop_fits P ->
  Q (State M (if owns_storage (enc_of_prop P) then S n else n)) (RVal (enc_of_prop P)) ->
  (forall x, only_allocation x -> X (State M (S n)) x) ->
  wp (U.settle E kernel_layout (U.ByValue (RClass C_Proposition)) (RLoc q)) Q X (State M n).
Proof.
  intros * Get Fit Done Fail.
  assert (St : NativeCxxUnitRules.settled kernel_layout (RClass C_Proposition) (enc_of_prop P)).
  { split; [intros xs; discriminate | reflexivity]. }
  pose proof (NativeCxxUnitRules.wp_unit_read E kernel_layout (RClass C_Proposition) q (enc_of_prop P) M M Name [] Q X n
    ltac:(discriminate) eq_refl Get eq_refl (statement_copies P Fit) St Done Fail) as Read.
  cbn [U.unit_of act] in Read.
  exact Read.
Qed.

Lemma branch_address : forall E sc env dt d p (rhs : bool) M j P,
  assoc "disjunction" env = Some (BObj dt d) ->
  fetch M d = Some (VPtr (Some p)) ->
  fetch M (member p (if rhs then F_right else F_left)) = Some (box (enc_of_prop P)) ->
  below j M ->
  pure (eval kernel_names kernel_global kernel_layout E kernel_tables (kernel E) sc env
    (disjunction_side rhs)) M j (refers M (enc_of_prop P)) only_allocation.
Proof.
  intros E sc env dt d p rhs M j P Name Ptr Box B.
  assert (Eq : (fun b => match intern kernel_names (side_name rhs) with
    | Some s => field_access (member_of (side_name rhs) (reference_fields kernel_tables)) s b
    | None => undefined end) = (fun b => field_access false (if rhs then F_right else F_left) b))
    by (destruct rhs;reflexivity).
  change (pure
    (r <- (a <- variable_named kernel_names kernel_global kernel_tables sc env "disjunction" ;
           b <- arrow (kernel E) (arrows kernel_tables) a ;
           (fun b => match intern kernel_names (side_name rhs) with
            | Some s => field_access (member_of (side_name rhs) (reference_fields kernel_tables)) s b
            | None => undefined end) b) ;
     dereference (kernel E) (stars kernel_tables) r)
     M j (refers M (enc_of_prop P)) only_allocation).
  rewrite Eq. unfold variable_named. rewrite Name.
  unfold pure. apply wp_chain. apply wp_chain_ret.
  apply wp_chain. apply (wp_now _ _ (State M j) (RLoc p)).
  { intros depth. cbv beta iota delta [arrow read pointee load chain memory NativeCxxMachine.ret]. rewrite Ptr. cbv beta iota. rewrite Ptr. reflexivity. }
  apply wp_ret. unfold dereference. apply wp_chain.
  eapply wp_load; [exact Box | reflexivity |].
  exact (box_star_spec E _ _ M M j Box (fun _ _ h => h) B).
Qed.

Lemma prop_init : forall E sc env e M n P,
  pure (eval kernel_names kernel_global kernel_layout E kernel_tables (kernel E) sc env e)
    M n (refers M (enc_of_prop P)) only_allocation -> prop_fits P ->
  pure (act (proposition_argument E sc env e)) M n (yields (enc_of_prop P)) only_allocation.
Proof.
  intros * Get Fit. unfold pure.
  apply wp_chain. eapply wp_pure; [exact Get | |].
  - intros j r Le (q & -> & Fetch). apply (reads_prop E M j q P _ _ Fetch Fit).
    + split; [reflexivity|]. split; [cbn [next]; destruct (owns_storage _); lia | reflexivity].
    + intros x X. exact (conj eq_refl (conj (le_S _ _ Le) X)).
  - intros j e' Le X. exact (conj eq_refl (conj Le X)).
Qed.

Theorem case_call : forall E sc env dt d gt g p (rhs : bool) M n P Q,
  assoc "disjunction" env = Some (BObj dt d) -> assoc "proposition" env = Some (BRef gt g) ->
  fetch M d = Some (VPtr (Some p)) ->
  fetch M (member p (if rhs then F_right else F_left)) = Some (box (enc_of_prop P)) ->
  fetch M g = Some (enc_of_prop Q) -> below n M -> prop_fits P -> prop_fits Q ->
  let us := arguments E sc env rhs in
  let k := kernel E implication in
  let res := yields (enc_of_prop (PImp P Q)) in
  pure (operands E false us k) M n res only_allocation /\
  all_orders us k (returns M n res) (returns M n only_allocation) (State M n).
Proof.
  intros E sc env dt d gt g p rhs M n P Q Name Goal Ptr Box AtG B Fit Wide us k res.
  apply (argument_orders rv E us k M n only_allocation
    [yields (enc_of_prop P); yields (enc_of_prop Q)]).
  - constructor.
    + intros j Le. apply prop_init; [|exact Fit].
      exact (branch_address E sc env dt d p rhs M j P Name Ptr Box (below_later n j M B Le)).
    + constructor; [|constructor]. intros j Le. apply prop_init; [|exact Wide].
      change (pure (variable_named kernel_names kernel_global kernel_tables sc env "proposition")
        M j (refers M (enc_of_prop Q)) only_allocation).
      unfold variable_named. rewrite Goal. apply wp_ret. split; [reflexivity|].
      split; [exact (le_n j)|]. exists g. split; [reflexivity | exact AtG].
  - destruct rhs; reflexivity.
  - intros j rs Le R. inversion R as [|? x ? xs X Rest]; subst.
    inversion Rest as [|? y ? ys Y Last]; subst. inversion Last; subst.
    unfold yields in X,Y. subst x y.
    apply pure_later; [exact Le|].
    exact (make_implication E (RVal (enc_of_prop P)) (RVal (enc_of_prop Q)) P Q M j
      (below_later _ _ _ B Le) eq_refl eq_refl Fit Wide).
  - intros j x Le H. exact (conj eq_refl (conj Le H)).
Qed.

Definition machine_argument sc ls e : L.operand :=
  L.Operand NativeCxxOperands.Action false false
    (L.sequel (NativeUnrSource.eval kernel_names kernel_global kernel_layout kernel_tables kernel_marks sc ls e)
      (fun r => L.sequel (L.into kernel_layout (RClass C_Proposition) r) (fun v => L.done (RVal v)))).

Definition dispatch sc ls rhs :=
  L.operands false (map (machine_argument sc ls) (choices rhs)) (NativeUnrSource.call implication).

Local Abbreviation linked_at E d env ls :=
  (linked E kernel_enter kernel_names kernel_global kernel_layout kernel_tables kernel_marks d env ls).
Local Abbreviation operand_at E d :=
  (same_operand E kernel_enter kernel_names kernel_global kernel_layout kernel_tables kernel_marks d).

(* Every arranged initialization order is available on the platform
   used by the source machine. Both numbered functions and member
   calls use that order, including their marked span conversions. *)
Theorem kernel_argument_orders : forall E sc env i es ms,
  In (i,es) parameter_calls ->
  modes_for (param_kinds kernel_tables) i (filter (fun e => negb (drops_self env e)) es) = Some ms ->
  let C := kernel (choosing_as E) in
  let us := NativeCxxSimpleCalls.call_roles kernel_names kernel_global kernel_layout
    (choosing_as E) kernel_tables C sc env es in
  let ws := prepared (value_unit (choosing_as E) kernel_layout) ms us in
  forall order run, arranged rv ws order run ->
  (exists code, forall k d s, in_any_order code ws k d s = run k d s) /\
  forall code, (forall k d s, in_any_order code ws k d s = run k d s) ->
  forall d s, (interfere ws = true -> turn E (next s) = code) ->
  forall ls, linked_at E d env ls ->
  let vs := NativeUnrSource.roles_in (NativeUnrSource.drops_self ls)
    (NativeUnrSource.rests kernel_names kernel_global kernel_layout kernel_tables sc ls)
    (NativeUnrSource.eval kernel_names kernel_global kernel_layout kernel_tables kernel_marks sc ls) es in
  let agrees := fun mark k k' =>
    let o := run k d (NativeCxxOrderBridge.begun ws s) in
    argument_units (choosing_as E) kernel_layout (Some ms) us k d s = o /\
    reaches E kernel_enter kernel_open o
      (NativeUnrSource.parameter_units kernel_layout kernel_marks mark (Some ms) vs k') s in
  agrees (NativeUnrSource.conversion_code kernel_marks sc ls i es) (C i)
    (NativeUnrSource.call (NativeUnrMarks.variant (NativeUnrMarks.mk_limit kernel_marks) i
      (NativeUnrSource.handed kernel_marks sc ls i es))) /\
  forall c q, agrees None (call_member C c i q) (NativeUnrSource.call_member c i q).
Proof.
  intros E sc env i es ms Here Modes C us ws order run Plan.
  split; [exact (NativeCxxOrderBridge.arranged_chosen _ _ _ _ Plan)|].
  intros code Pick d s Choice ls Names vs agrees.
  assert (Check : forallb (fun p => forallb (plain_expr widest) (snd p) &&
      short widest (snd p)) parameter_calls = true) by (vm_compute; reflexivity).
  pose proof (proj1 (forallb_forall _ _) Check _ Here) as Valid.
  cbn [snd] in Valid. apply andb_true_iff in Valid as [Plain Short].
  assert (Two : 2 <= widest) by (unfold widest; lia).
  assert (Few : List.length us <= widest) by (apply (roles_short widest Two); exact Short).
  assert (Width : List.length ws <= widest) by (unfold ws; rewrite prepared_length; exact Few).
  assert (Match : interfere ws = true ->
    ordered (List.length ws) (turn (choosing_as E) (next s)) (indexed 0 ws) =
    ordered (List.length ws) code (indexed 0 ws)).
  { intros Clash. now rewrite (orders_alike _ _ _ _ _ Width), (Choice Clash). }
  assert (Same : same_operands E kernel_enter kernel_names kernel_global kernel_layout
    kernel_tables kernel_marks d us vs).
  { apply (roles_realized E (choosing_as E) widest kernel_enter kernel_names kernel_global kernel_layout
      kernel_tables kernel_marks d C es sc env ls); [|exact Plain|exact Names].
    apply Forall_forall. intros e _ Ready sc' env' ls' Names'.
    exact (evaluation_realized E (choosing_as E) (answers_alike E) widest Two (tries_none E)
      (orders_alike E) kernel_enter kernel_names kernel_global kernel_layout kernel_tables kernel_marks d
      C (kernel_entered E d d) kernel_marked kernel_tabled e sc' env' ls' Ready Names'). }
  assert (Apply : forall mark k k',
    (forall rs, realizes E kernel_enter kernel_open d (k rs) (k' rs)) -> agrees mark k k').
  { intros mark k k' K. unfold agrees. cbv beta zeta.
    assert (Replay : argument_units (choosing_as E) kernel_layout (Some ms) us k d s =
      run k d (NativeCxxOrderBridge.begun ws s)).
    { destruct (interfere ws) eqn:Decision.
      - rewrite argument_units_order. cbv zeta. fold ws. rewrite Decision.
        unfold NativeCxxOrderBridge.begun. rewrite Decision. cbv beta.
        transitivity (in_any_order code ws (spread ws k) d (State (memory s) (S (next s)))).
        + unfold in_any_order. rewrite (Match eq_refl). reflexivity.
        + rewrite Pick. apply (NativeCxxOrderBridge.arranged_lengths _ _ _ _ Plan).
          intros rs t Len. rewrite (spread_applies _ _ _ _ (eq_sym Len)). reflexivity.
      - destruct (captured_initialization rv (choosing_as E) C sc env i es ms Here Modes order run Plan)
          as [other Quiet]. apply Quiet. intros Impossible. exfalso.
        exact (Bool.diff_false_true (eq_trans (eq_sym Decision) Impossible)). }
    split; [exact Replay|]. rewrite <- Replay.
    exact (corresponding_units E (choosing_as E) (answers_alike E) widest Two (tries_none E)
      (orders_alike E) kernel_enter kernel_names kernel_global kernel_layout kernel_tables kernel_marks d
      kernel_marked rv mark (Some ms) us vs Same Few k k' K s). }
  split.
  - apply Apply. apply (kernel_entered E d d).
  - intros c q. apply Apply. apply (realizes_call_member E kernel_enter kernel_names kernel_global
      kernel_layout kernel_tables kernel_marks d C (kernel_entered E d d)).
Qed.

(* Pick the code before constructing the evaluator operands. Only this
   turn changes. All allocation answers and subsequent turns remain E's. *)
Corollary kernel_turned_call : forall E sc env i es ms d s code,
  In (i,es) parameter_calls ->
  modes_for (param_kinds kernel_tables) i (filter (fun e => negb (drops_self env e)) es) = Some ms ->
  let F := NativeCxxOrderBridge.turning E (fun j => if Nat.eqb j (next s) then code else turn E j) in
  forall ls, linked_at F d env ls ->
  let C := kernel (choosing_as F) in
  let us := NativeCxxSimpleCalls.call_roles kernel_names kernel_global kernel_layout
    (choosing_as F) kernel_tables C sc env es in
  let ws := prepared (value_unit (choosing_as F) kernel_layout) ms us in
  let o := in_any_order code ws (C i) d (NativeCxxOrderBridge.begun ws s) in
  eval kernel_names kernel_global kernel_layout (choosing_as F) kernel_tables C sc env
    (ECall (EFunction i) es) d s = o /\
  reaches F kernel_enter kernel_open o
    (NativeUnrSource.eval kernel_names kernel_global kernel_layout kernel_tables kernel_marks
      sc ls (ECall (EFunction i) es)) s.
Proof.
  intros * Here Modes F ls Names C us ws o.
  assert (Pick : turn F (next s) = code).
  { unfold F, NativeCxxOrderBridge.turning. cbn [turn]. now rewrite Nat.eqb_refl. }
  destruct (NativeCxxOrderBridge.chosen_arranged_run rv (List.length ws) code ws eq_refl) as [order Plan].
  destruct (proj2 (kernel_argument_orders F sc env i es ms Here Modes order _ Plan) code
    (NativeCxxOrderBridge.in_any_order_run rv code ws) d s (fun _ => Pick) ls Names)
    as [[Direct Machine] _].
  unfold o. rewrite NativeCxxOrderBridge.in_any_order_run. split.
  - rewrite NativeCxxSimpleCalls.direct_with_modes, Modes. exact Direct.
  - assert (Kept : filter (fun e => negb (NativeUnrSource.drops_self ls e)) es =
        filter (fun e => negb (drops_self env e)) es).
    { apply filter_ext_in. intros e _. rewrite (linked_drops _ _ _ _ _ _ _ _ env ls e Names). reflexivity. }
    cbn [NativeUnrSource.eval]. rewrite Kept, Modes. exact Machine.
Qed.

Lemma machine_op : forall E near sc env ls e, linked_at E near env ls ->
  moved_names e = [] -> plain_expr widest e = true ->
  operand_at E near (proposition_argument (choosing_as E) sc env e) (machine_argument sc ls e).
Proof.
  intros * Names N Plain.
  split; [reflexivity|]. split.
  - apply realizes_sequel.
    + exact (evaluation_realized E (choosing_as E) (answers_alike E) widest ltac:(unfold widest;lia)
        (tries_none E) (orders_alike E) kernel_enter kernel_names kernel_global kernel_layout kernel_tables
        kernel_marks near (kernel (choosing_as E)) (kernel_entered E near near) kernel_marked kernel_tabled
        e sc env ls Plain Names).
    + intros r. apply realizes_sequel; [apply (realizes_into E (choosing_as E) (answers_alike E))|].
      intros v. apply realizes_ret.
  - cbn [proposition_argument U.unit_of operand_of spent]. rewrite N.
    split; [constructor|]. split; [reflexivity|]. intros H. discriminate.
Qed.

Lemma dispatch_realized : forall E near sc env ls rhs,
  linked_at E near env ls ->
  realizes E kernel_enter kernel_open near
    (operands (choosing_as E) false (arguments (choosing_as E) sc env rhs)
      (kernel (choosing_as E) implication))
    (dispatch sc ls rhs).
Proof.
  intros * Names.
  unfold dispatch.
  apply (realizes_operands E (choosing_as E) widest ltac:(unfold widest;lia) (tries_none E)
    (orders_alike E) kernel_enter kernel_names kernel_global kernel_layout kernel_tables kernel_marks near).
  - constructor; [exact (machine_op E near sc env ls (disjunction_side rhs) Names eq_refl eq_refl)|].
    constructor; [exact (machine_op E near sc env ls (EId "proposition" []) Names eq_refl eq_refl)|constructor].
  - unfold widest. change (2 <= 9). lia.
  - intros rs. exact (kernel_realized E near near implication rs).
Qed.

(* The call reads only the two local names, even with other locals or a
   lambda in scope. *)
Definition two_names dt d gt g :=
  [("disjunction", LObj dt d); ("proposition", LRef gt g)].

Lemma just_names : forall sc ls dt d gt g rhs,
  assoc "disjunction" ls = Some (LObj dt d) -> assoc "proposition" ls = Some (LRef gt g) ->
  dispatch sc ls rhs = dispatch sc (two_names dt d gt g) rhs.
Proof.
  intros * Name Goal.
  unfold dispatch, choices. cbn [map].
  assert (Names : forall x, x = "disjunction" \/ x = "proposition" ->
    NativeUnrSource.variable_named kernel_names kernel_global kernel_tables sc ls x =
    NativeUnrSource.variable_named kernel_names kernel_global kernel_tables sc (two_names dt d gt g) x).
  { intros x [-> | ->]; unfold NativeUnrSource.variable_named; [rewrite Name|rewrite Goal]; reflexivity. }
  unfold machine_argument, disjunction_side. cbn [NativeUnrSource.eval].
  rewrite (Names "disjunction" (or_introl eq_refl)), (Names "proposition" (or_intror eq_refl)).
  reflexivity.
Qed.


Lemma captured_dispatch : forall sc ls gt g rhs,
  assoc "proposition" ls = Some (LRef gt g) ->
  NativeUnrSource.eval kernel_names kernel_global kernel_layout kernel_tables kernel_marks sc ls
    (ECall (EFunction implication) (choices rhs)) = dispatch sc ls rhs.
Proof.
  intros * Name.
  assert (Kept : NativeUnrSource.drops_self ls (EId "proposition" []) = false)
    by (cbn [NativeUnrSource.drops_self]; rewrite Name; reflexivity).
  unfold choices. cbn [NativeUnrSource.eval NativeUnrSource.roles_in NativeUnrSource.handed filter].
  rewrite Kept. destruct rhs; reflexivity.
Qed.

(* Through the body of the captured function, including exception delivery
   at the call's actual allocation request and restoration of the heap. *)
Theorem case_runs : forall E sc ls dt d gt g p (rhs : bool) M n P Q,
  assoc "disjunction" ls = Some (LObj dt d) -> assoc "proposition" ls = Some (LRef gt g) ->
  fetch M d = Some (VPtr (Some p)) ->
  fetch M (member p (if rhs then F_right else F_left)) = Some (box (enc_of_prop P)) ->
  fetch M g = Some (enc_of_prop Q) -> below n M -> prop_fits P -> prop_fits Q ->
  exists j, n <= j /\
  ((forall k K, comes E kernel_enter kernel_open (Running
      (NativeUnrSource.eval kernel_names kernel_global kernel_layout kernel_tables kernel_marks sc ls
         (ECall (EFunction implication) (choices rhs)) k) K (State M n))
    (Running (k (RVal (enc_of_prop (PImp P Q)))) K (State M j))) \/
  (exists x, only_allocation x /\ forall k K,
    leads E kernel_enter kernel_open (fun es => caused E es x)
      (Running
      (NativeUnrSource.eval kernel_names kernel_global kernel_layout kernel_tables kernel_marks sc ls
         (ECall (EFunction implication) (choices rhs)) k) K (State M n)) (Unwound x K (State M j)))).
Proof.
  intros E sc ls dt d gt g p rhs M n P Q Name Goal Ptr Box AtG B Fit Wide.
  rewrite (captured_dispatch sc ls gt g rhs Goal), (just_names sc ls dt d gt g rhs Name Goal).
  set (ns := two_names dt d gt g).
  set (env := [("disjunction", BObj dt d); ("proposition", BRef gt g)]).
  destruct (proj1 (case_call (choosing_as E) sc env dt d gt g p rhs M n P Q
    eq_refl eq_refl Ptr Box AtG B Fit Wide)) as (o & [m End] & Post).
  assert (Names : linked_at E m env ns).
  { constructor; [repeat split|]. constructor; [repeat split|constructor]. }
  pose proof (dispatch_realized E m sc env ns rhs Names (State M n)) as Run.
  rewrite (End m (le_n m)) in Run.
  destruct o as [[N j] y|[N j] x| |]; try contradiction.
  - destruct Post as [Eq [Le Got]]. cbn [memory] in Eq. subst N.
    unfold yields in Got. subst y. exists j. split; [exact Le | left;exact Run].
  - destruct Post as [Eq [Le Fail]]. cbn [memory] in Eq. subst N.
    exists j. split; [exact Le|]. right. exists x. split; [exact Fail|].
    intros k K. eapply leads_weaken; [exact (Run k K)|]. intros es Paid. exact (Paid Fail).
Qed.

(* Right-first must expose the second copy's failure at the first request. *)
Definition small := PImp PFalse PFalse.
Definition large := PImp small PFalse.
Definition disjunction := Place 0 (Some 0) [PField F_node; PAlt 4].
Definition objects :=
  [(0, Cell 0 (enc_of_prop (POr small small))); (1, Cell 0 (VPtr (Some disjunction))); (2, Cell 0 (enc_of_prop large))].
Definition example_env :=
  [("disjunction", BObj RPtr (at_cell 1)); ("proposition", BRef (RClass C_Proposition) (at_cell 2))].
Definition example_scope := Scope [] "" "" [].
Definition cause (n : nat) : reply :=
  Reply 0 (fun z => (2*z)%Z) false (fun i _ => Nat.eqb n 4 && Nat.eqb i 2) n (Z.le_refl 0).
Definition order_platform := replying plain_platform cause.

Definition selected :=
  eval kernel_names kernel_global kernel_layout order_platform kernel_tables (kernel order_platform)
    example_scope example_env (ECall (EFunction implication) (choices false)).
Definition together (code : nat) :=
  in_any_order code (arguments order_platform example_scope example_env false)
    (kernel order_platform implication).

Theorem requests_in_order :
  let actual := operands order_platform false (arguments order_platform example_scope example_env false)
    (kernel order_platform implication) in
  together 0 8 (State objects 4) =
    Some (Returned (State objects 14) (RVal (enc_of_prop (PImp small large)))) /\
  selected 8 (State objects 3) = actual 8 (State objects 3) /\
  actual 8 (State objects 3) = together 1 8 (State objects 4) /\
  together 1 8 (State objects 4) = Some (Raised (State objects 5) AllocationFailure).
Proof. vm_compute. repeat split. Qed.

(* The same two outcomes on the captured source machine, with its real
   continuation and full stack.  A failed copy must unwind before entry. *)
Theorem requests_in_machine :
  let ls := two_names RPtr (at_cell 1) (RClass C_Proposition) (at_cell 2) in
  let source := NativeUnrSource.eval kernel_names kernel_global kernel_layout kernel_tables
    kernel_marks example_scope ls (ECall (EFunction implication) (choices false)) in
  forall k K,
    comes (NativeCxxOrderBridge.turning order_platform (fun _ => 0)) kernel_enter kernel_open
      (Running (source k) K (State objects 3))
      (Running (k (RVal (enc_of_prop (PImp small large)))) K (State objects 14)) /\
    leads order_platform kernel_enter kernel_open (fun es => caused order_platform es AllocationFailure)
      (Running (source k) K (State objects 3)) (Unwound AllocationFailure K (State objects 5)).
Proof.
  intros ls source k K. unfold source.
  rewrite (captured_dispatch example_scope ls (RClass C_Proposition) (at_cell 2) false eq_refl).
  assert (Names : forall E, linked_at E 8 example_env ls).
  { intros E. constructor; [repeat split|]. constructor; [repeat split|constructor]. }
  pose proof (fun E => dispatch_realized E 8 example_scope example_env ls false
    (Names E) (State objects 3)) as Run.
  split.
  - specialize (Run (NativeCxxOrderBridge.turning order_platform (fun _ => 0))).
    match type of Run with context [operands ?E false ?us ?fn] =>
      assert (Ok : operands E false us fn 8 (State objects 3) =
        Some (Returned (State objects 14) (RVal (enc_of_prop (PImp small large)))))
        by (vm_compute; reflexivity)
    end.
    rewrite Ok in Run. exact (Run k K).
  - specialize (Run order_platform).
    match type of Run with context [operands ?E false ?us ?fn] =>
      assert (Fail : operands E false us fn 8 (State objects 3) =
        Some (Raised (State objects 5) AllocationFailure)) by (vm_compute; reflexivity)
    end.
    rewrite Fail in Run. eapply leads_weaken; [exact (Run k K)|]. intros es Paid. exact (Paid eq_refl).
Qed.
