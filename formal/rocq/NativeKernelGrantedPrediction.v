(* The premises of granted_prediction are met at a comparison site. The run of
   NativeKernelGrantedCheck comes to none of these sites. The call of check on
   row 6 of the integer table, that x / d * d fits for unsigned x and d, with
   the evidence that names the row, comes to one: the call of p2 that int_row
   builds the product with. Its third and fourth operands are calls, which may
   run in either order. frugal has storage for the operations at which this run
   asks and for those at which the site asks in either order, and refuses every
   request of any other operation. *)
From Stdlib Require Import List String ZArith Bool Arith Lia.
From CppL Require Import NativeUnrTarget Syntax IntFacts NativeTypeAdmission NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue
  NativeCxxPlatform NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxSemantics NativeCxxPermutations NativeKernelObjects
  NativeKernelEncoding NativeKernelInterface NativeKernelTrees NativeKernelProgram KernelEntry NativeObligations.
From CppL Require Import NativeUnrMachine NativeUnrRealize NativeUnrProgram NativeUnrRun NativeKernelRunRequests NativeKernelPolicyRequests
  NativeKernelSiteRequests NativeKernelGrantedCheck NativeKernelGrantedSite.
From CppL Require Import NativeKernelSubscriptAllocation NativeKernelEntryOrder NativeKernelCallSites NativeKernelFloatFactoryResults
  NativeKernelDirectReplay NativeKernelDirectDepths NativeKernelOperandChoice NativeKernelAdaptiveOrder NativeKernelOrderCompiler
  NativeKernelOrderTrace NativeKernelAdaptiveDepths NativeKernelIntegerFactoryParts NativeKernelIntegerFactoryNames
  NativeKernelIntegerFactoryLive NativeKernelIntegerFactoryCheck NativeKernelIntegerFactoryZero NativeKernelNestedRowResults
  NativeKernelComparisonExits NativeKernelPredictedDepth NativeKernelPredictionSites.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(* The goal is row 6 at 8 unsigned bits. *)
Definition product : term := Prim MulFits 8 false [Prim OQuot 8 false [Var 1; Var 0]; Var 0].
Definition fact_goal : prop := PAll (TInt 8 false) (PAll (TInt 8 false) (PEq (TInt 1 false) product (Lit 1 false 1))).
Lemma fact_goal_is : int_row 6 [TInt 8 false] = Some fact_goal.
Proof. reflexivity. Qed.
Definition fact_arguments : list rv :=
  [RVal (enc_context [] None); RVal (enc_of_prop fact_goal); RVal (enc_evid (NEInt 6 [encode_native_type (TInt 8 false)]));
   RVal (enc_limits declared_limits)].
Definition fact_start : config := Running (Text.call entry_point fact_arguments Return) [] caller.

(* The site in the body of int_row. *)
Definition row_id : positive := int_fact_function "int_row" 0.
Definition row_body : func := function_at row_id.
Definition pair_id : positive := int_fact_function "p2" 0.
Definition variable_id : positive := int_fact_function "var" 0.
Definition truth_id : positive := int_fact_function "is1" 0.
Definition quotient_argument : expr :=
  ECall (EFunction pair_id) [EId "PrimOp::Quotient" []; EId "t" []; ECall (EFunction variable_id) [EInt 1 SufNone];
    ECall (EFunction variable_id) [EInt 0 SufNone]].
Definition divisor_argument : expr := ECall (EFunction variable_id) [EInt 0 SufNone].
Definition product_arguments : list expr := [EId "PrimOp::MulFits" []; EId "t" []; quotient_argument; divisor_argument].
Lemma row_found : table_lookup row_id kernel_functions = Some row_body.
Proof. vm_cast_no_check (eq_refl (Some row_body)). Qed.
Lemma row_member : In (row_id, row_body) kernel_functions.
Proof. exact (found_member _ _ _ row_found). Qed.
Lemma product_integer : In (pair_id, product_arguments) (integer_sites row_id row_body).
Proof. vm_compute. repeat (first [left; reflexivity | right]). Qed.
Lemma product_member : In (pair_id, product_arguments) (body_sites row_body).
Proof. vm_compute. repeat (first [left; reflexivity | right]). Qed.

(* The run comes to the site at the second group of operands after the call of
   int_row: the first is that of the call of all2 around it. *)
Definition opens (x : config) : bool := match x with Running (Choose _) _ _ => true | _ => false end.
Definition next_group (E : platform) (x : option config) : option config :=
  match x with
  | Some x => match step E kernel_enter kernel_open 0 x with Some (_, y) => onward E opens 4000 y | None => None end
  | None => None
  end.
Local Abbreviation site_of E := (next_group E (next_group E (onward E (calls row_id) 4000 fact_start))).
Definition store_of (x : option config) : state := match x with Some (Running _ _ s) => s | _ => caller end.

(* The names of the body at the site, the two parameters and the constants t and
   zero, are the last four objects that the run has made before it
   (product_cells). *)
Definition plenty : platform := choosing_as plain_platform.
Definition first_store : state := Eval vm_compute in store_of (site_of plenty).
Definition made (n : nat) : place := match nth_error (memory first_store) n with Some (a, _) => at_cell a | None => at_cell 0 end.
Definition zero_cell : place := made 0.
Definition type_cell : place := made 1.
Definition types_cell : place := made 2.
Definition row_cell : place := made 3.
Definition declared (t : cty) : rty := match resolved kernel_names (scope_of row_body) t with Some u => u | None => RAny end.
Definition product_names : environment :=
  [("zero", BObj (declared (TyName "Term" [])) zero_cell); ("t", BObj (declared (TyName "IntType" [])) type_cell);
   ("types", BObj (declared (TyName "std::span" [TyName "Type" []])) types_cell);
   ("row", BObj (declared (TyName "std::uint32_t" [])) row_cell)].
Definition product_links : links :=
  [("zero", LObj (declared (TyName "Term" [])) zero_cell); ("t", LObj (declared (TyName "IntType" [])) type_cell);
   ("types", LObj (declared (TyName "std::span" [TyName "Type" []])) types_cell);
   ("row", LObj (declared (TyName "std::uint32_t" [])) row_cell)].
Lemma product_linked : forall E, text_names E product_names product_links.
Proof. intros E near. repeat (constructor; [split; [reflexivity | split; reflexivity]|]). constructor. Qed.
Lemma product_valid : forall E, valid_environment E product_names.
Proof. intros E. unfold product_names. repeat apply valid_object. apply empty_environment_valid. Qed.

(* The texts of the two operands that are calls, and the site in both orders. *)
Definition text_of (e : expr) : L.prog rv :=
  Text.eval kernel_names kernel_global kernel_layout kernel_tables kernel_marks (scope_of row_body) product_links e.
Definition operator_value : rv := RVal (VEnum E_PrimOp (Z.of_nat (op_number MulFits))).
Definition product_call (r s : rv) : L.prog rv :=
  site_call row_body product_links pair_id product_arguments [operator_value; RLoc type_cell; r; s].
Definition quotient_first : L.prog rv := L.sequel (text_of quotient_argument) (fun r => L.sequel (text_of divisor_argument) (product_call r)).
Definition divisor_first : L.prog rv :=
  L.sequel (text_of divisor_argument) (fun s => L.sequel (text_of quotient_argument) (fun r => product_call r s)).

(* Storage for the run and for the site in both orders. *)
Definition fact_needed : list nat := Eval vm_compute in asking plenty 4000 fact_start.
Definition either_order : list nat := Eval vm_compute in
  asking plenty 4000 (Running (quotient_first Return) [] (tick first_store)) ++
  asking plenty 4000 (Running (divisor_first Return) [] (tick first_store)).
Definition frugal : platform := only_at (fact_needed ++ either_order).
Theorem frugal_refuses : ~ refuses_nothing frugal.
Proof.
  intros None. pose proof (only_at_refuses (fact_needed ++ either_order) 0 0 (characters 1) eq_refl) as R. fold frugal in R.
  rewrite None in R. discriminate R.
Qed.

(* The store before the site, the value of the site, which int_row hands to is1,
   and the store at that call. *)
Definition passed_on (E : platform) (x : option config) : option (state * (list rv * state)) :=
  match x with
  | Some x => if opens x then option_map (fun found => (store_of (Some x), found)) (called (onward E (calls truth_id) 4000 x)) else None
  | None => None
  end.
Definition product_run : option (state * (list rv * state)) := Eval vm_compute in passed_on frugal (site_of frugal).
Definition product_store : state := match product_run with Some (s, _) => s | None => caller end.
Definition product_left : state := match product_run with Some (_, (_, s)) => s | None => caller end.
Definition product_value : rv := RVal (enc_of_term product).
Lemma product_run_is : passed_on frugal (site_of frugal) = Some (product_store, ([product_value], product_left)).
Proof. vm_cast_no_check (eq_refl (Some (product_store, ([product_value], product_left)))). Qed.
Lemma next_group_runs : forall E x y, next_group E (Some x) = Some y -> exists es, runs E kernel_enter kernel_open x es y.
Proof.
  intros E x y H. cbn [next_group] in H. destruct (step E kernel_enter kernel_open 0 x) as [[e z]|] eqn:Move; [|discriminate H].
  destruct (onward_runs E opens 4000 z y H) as [_ [es Run]]. exists (e :: es). exact (Next E kernel_enter kernel_open 0 x e z es y Move Run).
Qed.
Lemma passed_on_runs : forall E s args t, passed_on E (site_of E) = Some (s, (args, t)) -> exists before bs k J r between g K after l L,
  runs E kernel_enter kernel_open fact_start before (Running (Invoke row_id bs k) J r) /\
  runs E kernel_enter kernel_open (Running (Invoke row_id bs k) J r) between (Running (Choose g) K s) /\
  runs E kernel_enter kernel_open (Running (Choose g) K s) after (Running (Invoke truth_id args l) L t).
Proof.
  intros E s args t. generalize fact_start. intros start H.
  destruct (onward E (calls row_id) 4000 start) as [x|] eqn:Row; [|discriminate H].
  destruct (onward_runs _ _ _ _ _ Row) as [Stop [before First]].
  destruct (next_group E (Some x)) as [m|] eqn:Outer; [|discriminate H].
  destruct (next_group E (Some m)) as [y|] eqn:Inner; [|discriminate H].
  destruct (next_group_runs _ _ _ Outer) as [es One]. destruct (next_group_runs _ _ _ Inner) as [fs Two].
  cbn [passed_on] in H. destruct (opens y) eqn:At; [|discriminate H].
  destruct (called (onward E (calls truth_id) 4000 y)) as [[bs' u]|] eqn:Goes; [|discriminate H]. cbn [option_map] in H. injection H as Same -> ->.
  destruct (called_runs E truth_id 4000 y _ _ Goes) as (after & l & L & Last).
  destruct x as [c J r|e J r|o]; try discriminate Stop. destruct c; try discriminate Stop. cbn [calls] in Stop. apply Pos.eqb_eq in Stop. subst.
  destruct y as [c K v|e K v|o]; try discriminate At. destruct c; try discriminate At. cbn [store_of].
  exists before. do 3 eexists. exists r, (es ++ fs). do 2 eexists. exists after, l, L.
  split; [exact First|]. split; [exact (runs_trans _ _ _ _ _ _ _ _ One Two) | exact Last].
Qed.
(* The run of check comes to the call of int_row, from there to the site, and
   from the site to is1 with the value of the site. *)
Theorem product_reached : exists before args k J s between g K after l L,
  runs frugal kernel_enter kernel_open fact_start before (Running (Invoke row_id args k) J s) /\
  runs frugal kernel_enter kernel_open (Running (Invoke row_id args k) J s) between (Running (Choose g) K product_store) /\
  runs frugal kernel_enter kernel_open (Running (Choose g) K product_store) after (Running (Invoke truth_id [product_value] l) L product_left).
Proof.
  exact (passed_on_runs frugal _ _ _ product_run_is).
Qed.
(* What the cells of the names hold at the site. *)
Lemma product_cells : fetch (memory product_store) row_cell = Some (V_index 6) /\
  (exists p, fetch (memory product_store) types_cell = Some (VSpan p 0 1)) /\
  fetch (memory product_store) type_cell = Some (V_int 8 false) /\ fetch (memory product_store) zero_cell = Some (enc_of_term (Lit 8 false 0)).
Proof. split; [reflexivity|]. split; [eexists; reflexivity|]. split; reflexivity. Qed.

(* comparison_ready asks that no name of the body hides an operator, and that t
   is an integer type of a width in range. *)
Lemma product_clear : primitive_clear product_names.
Proof.
  intros x o H. destruct (assoc x product_names) as [b|] eqn:Name; [exfalso|reflexivity]. unfold product_names in Name. cbn [assoc] in Name.
  destruct (String.eqb_spec x "zero") as [->|_]; [discriminate H|]. destruct (String.eqb_spec x "t") as [->|_]; [discriminate H|].
  destruct (String.eqb_spec x "types") as [->|_]; [discriminate H|]. destruct (String.eqb_spec x "row") as [->|_]; [discriminate H|].
  discriminate Name.
Qed.
Theorem product_ready : comparison_ready row_id row_body pair_id product_arguments product_names (memory product_store).
Proof.
  do 5 left. right. split; [exact product_integer|]. split; [exact product_clear|]. exists type_cell, zero_cell, 8, false. split.
  - split; [eexists; left; reflexivity|]. split; [exact (proj1 (proj2 (proj2 product_cells))) | reflexivity].
  - intros Zero. exfalso. vm_compute in Zero. discriminate Zero.
Qed.
Lemma product_store_below : forallb (fun c => Nat.ltb (fst c) (next product_store)) (memory product_store) = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma product_below : below (next product_store) (memory product_store).
Proof. exact (keys_below _ _ product_store_below). Qed.

(* Whatever the policy, the texts of the replay are the site in one of the two
   orders: the operator and the name t take no step. *)
Lemma planned_two : forall (a b : rv) (p q : L.prog rv) plan body c,
  planned plan [(fun k => k a); (fun k => k b); p; q] body c = L.sequel p (fun r => L.sequel q (fun s => body [a; b; r; s])) c \/
  planned plan [(fun k => k a); (fun k => k b); p; q] body c = L.sequel q (fun s => L.sequel p (fun r => body [a; b; r; s])) c.
Proof.
  intros a b p q plan body c. destruct plan as [|i plan]; [left; reflexivity|]. destruct i as [|[|[|[|i]]]];
    (destruct plan as [|j plan]; [first [left; reflexivity | right; reflexivity]|]; destruct j as [|[|[|j]]];
      (destruct plan as [|k plan]; [first [left; reflexivity | right; reflexivity]|]; destruct k as [|[|k]];
        (destruct plan as [|l plan]; [first [left; reflexivity | right; reflexivity]|]; destruct l as [|l]; destruct plan;
          first [left; reflexivity | right; reflexivity]))).
Qed.
Lemma product_texts : site_texts row_body product_links product_arguments =
  [(fun k => k operator_value); (fun k => k (RLoc type_cell)); text_of quotient_argument; text_of divisor_argument].
Proof. reflexivity. Qed.
Lemma product_starts :
  NativeCxxOrderBridge.started (entry_roles frugal (kernel frugal) row_body product_names product_arguments) product_store = tick product_store.
Proof. vm_cast_no_check (eq_refl (tick product_store)). Qed.
(* The site asks twice, in the order of the platform and in either order. *)
Lemma source_counted : counted frugal 4000 0 (Running (call_text row_body product_links pair_id product_arguments Return) [] product_store) = Some 2.
Proof. vm_cast_no_check (eq_refl (Some 2)). Qed.
Lemma quotient_counted : counted frugal 4000 0 (Running (quotient_first Return) [] (tick product_store)) = Some 2.
Proof. vm_cast_no_check (eq_refl (Some 2)). Qed.
Lemma divisor_counted : counted frugal 4000 0 (Running (divisor_first Return) [] (tick product_store)) = Some 2.
Proof. vm_cast_no_check (eq_refl (Some 2)). Qed.
(* Storage for the run alone would not do: the other order asks at another
   operation. *)
Lemma orders_differ : exists op, In op either_order /\ ~ In op fact_needed.
Proof.
  assert (Some_op : existsb (fun op => negb (existsb (Nat.eqb op) fact_needed)) either_order = true) by reflexivity.
  apply existsb_exists in Some_op as (op & Here & Not). exists op. split; [exact Here|]. intros There. apply negb_true_iff in Not.
  assert (Yes : existsb (Nat.eqb op) fact_needed = true) by (apply existsb_exists; exists op; split; [exact There | apply Nat.eqb_refl]).
  rewrite Yes in Not. discriminate Not.
Qed.
Theorem product_source_granted : grants frugal (call_text row_body product_links pair_id product_arguments) product_store.
Proof. exact (counted_grants frugal _ _ 4000 _ source_counted). Qed.
Theorem product_granted : forall pick, grants_replay frugal row_body product_names product_links pair_id product_arguments pick product_store.
Proof.
  intros pick d o _. rewrite product_starts, product_texts.
  destruct (planned_two operator_value (RLoc type_cell) (text_of quotient_argument) (text_of divisor_argument)
    (itinerary pick (entry_roles frugal (kernel frugal) row_body product_names product_arguments) d (tick product_store))
    (site_call row_body product_links pair_id product_arguments) Return) as [Same|Same];
  [destruct (counted_grants frugal quotient_first _ 4000 _ quotient_counted) as [sigma Grant]
  |destruct (counted_grants frugal divisor_first _ 4000 _ divisor_counted) as [sigma Grant]];
  exists sigma; intros op part ds Ask; apply (Grant op part ds); unfold asks_for in *; rewrite Same in Ask; exact Ask.
Qed.

(* granted_prediction speaks of this site: from one depth on the call and the
   replay by any policy return the product. *)
Lemma product_end : row_source frugal row_body product_names pair_id product_arguments 40 product_store = Some (Returned product_left product_value).
Proof. vm_cast_no_check (eq_refl (Some (Returned product_left product_value))). Qed.
Theorem product_predicted : exists b,
  (exists t, memory t = memory product_store /\ forall d, b <= d ->
    row_source frugal row_body product_names pair_id product_arguments d product_store = Some (Returned t product_value)) /\
  forall pick, exists t, memory t = memory product_store /\ forall d, b <= d ->
    adaptive_call frugal row_body product_names pair_id product_arguments pick d product_store = Some (Returned t product_value).
Proof.
  destruct (granted_prediction row_id row_body pair_id product_arguments frugal product_names (memory product_store) (next product_store)
    row_member product_member product_below product_ready (product_valid frugal) (only_at_names_no_trial _) product_links (product_linked frugal))
    as (p & b & Source & Each).
  destruct (Source product_source_granted) as (t & Heap & _ & Later).
  assert (Value : response p t = Returned product_left product_value).
  { pose proof (source_valid frugal row_body product_names pair_id product_arguments (product_valid frugal) eq_refl) as Valid.
    exact (depth_only_exit _ _ Valid product_store _ (depth_result _ _ Valid _ _ _ product_end) b _ (Later b (le_n b))). }
  destruct p as [r|]; [|discriminate Value]. injection Value as -> ->. exists b. split.
  - exists product_left. exact (conj Heap Later).
  - intros pick. destruct (Each pick (product_granted pick)) as (u & Same & _ & All). exists u. exact (conj Same All).
Qed.
