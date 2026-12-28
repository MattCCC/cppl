(* Builder::variable, from the live local term through the two
   emplace calls to Builder::bound. Keep all machine picks, both
   returns of allocation, and the changes of Builder generation. *)
From Stdlib Require Import List String Bool ZArith Arith Lia Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxSemantics
  NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelInterface NativeKernelLinearState NativeKernelOrderedTable
  NativeUnrTarget NativeUnrMachine NativeUnrLibrary NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform
  NativeUnrKernelMembers NativeUnrPlatforms NativeUnrBufferMachine NativeUnrTableMachine NativeUnrTableStored
  NativeUnrTableTree NativeUnrTableLogic NativeUnrTableSearch NativeUnrTableAgreement NativeUnrTableCompared
  NativeUnrTableDispatch NativeUnrTablePickedPolicy NativeUnrTablePickedWalk NativeUnrTableCallbacks
  NativeUnrTablePickedDivisions NativeUnrTablePickedHost NativeUnrTableProjection NativeUnrTablePicks
  NativeUnrTableBuilder NativeUnrTableBirth NativeUnrTableArguments NativeUnrTableDepth
  NativeUnrTableRegistration NativeUnrTableRegistrationInput.
From CppL Require Syntax NativeCxxLogic NativeCxxOperands NativeKernelLinear NativeKernelTrees
  NativeUnrBufferEndpoint NativeUnrBufferHost NativeUnrBufferClient NativeUnrBufferEvidence
  NativeUnrTableStable NativeUnrRun NativeUnrSource NativeUnrMarks NativeKernelProjectionApart
  NativeKernelOrderedTableHeights NativeKernelLinearMembers NativeCxxHeapLogic
  NativeCxxOrderBridge NativeUnrTableSites NativeUnrTableInsertCalls
  NativeUnrTableTurns NativeUnrTableQuestions NativeUnrTableStack NativeUnrTableInsert.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Abbreviation source i pi := (course drawing reply event count (stepping i) pi).
Local Abbreviation fuel_place a := (NativeCxxValue.member (at_cell a) F_fuel_).
Local Abbreviation turning := NativeCxxOrderBridge.turning.
Local Abbreviation outside := NativeUnrTableTurns.outside.
Local Abbreviation digits := NativeUnrTableTurns.digits.
Local Abbreviation table_in := NativeUnrTableSites.table_in.
Local Abbreviation table_clock := NativeUnrTableQuestions.table_clock.

Definition record_variable :=
  SExpr (ECall (EMember (EId "variables_" []) "emplace")
      [ECall (EId "std::move" []) [EId "key" []]; EId "index" []]).
Definition single_decl := SDecl (TyName "Expression" []) "single" INone.
Definition single_insert :=
  SExpr (ECall (EMember (EMember (EId "single" []) "terms") "emplace")
    [EId "index" []; EBraced (TyName "Wide" []) [EInt 1 SufNone]]).
Definition single_bound :=
  SIf false
    (SDecl TyAuto "bounded" (IEq
      (ECall (EMethod EThis true 89 455) [EId "single" []; EId "type" []])))
    (CExpr (EUn UNot (EId "bounded" [])))
    (SBlock (SReturn (Some (ECall (EId "std::unexpected" [])
         [ECall (EMember (EId "bounded" []) "error") []])))) SSkip.
Definition coefficient tail := SSeq single_decl (SSeq single_insert (SSeq single_bound tail)).
Definition variable_tail kind cur tail cont env :=
  run_statement kind cur env (SSeq record_variable (coefficient tail)) cont.
Definition vars p := NativeCxxValue.member (at_cell p) F_variables_.
Definition terms p := NativeCxxValue.member (at_cell p) F_terms.

Lemma registration_flow_site : exists f frame check key lookup limit index
    conversion result yes no rest,
  kernel_function 443 = Some f /\ scope_of f = division_scope /\
  fn_body f = Some (SBlock (SSeq frame (SSeq check (SSeq key (SSeq lookup (SSeq limit (SSeq index
    (SSeq (SExpr registration_expr) (SSeq term_local (SSeq record_variable (coefficient
      (SSeq (division_selection conversion result yes no) rest)))))))))))).
Proof.
  let decl := eval vm_compute in (kernel_function 443) in
  let code := match decl with Some ?f => f end in
  exists code. do 11 eexists. split; [vm_compute; reflexivity|]. split; reflexivity.
Qed.

Local Ltac next_command :=
  lazymatch goal with |- goes ?E ?enter ?open ?rs (Running ?cmd ?K ?s) ?z =>
    let cmd := eval hnf in cmd in change (goes E enter open rs (Running cmd K s) z)
  end.

(* The first call uses Arrange and the second uses Choose. In each
   case the two operands have the same continuation in both orders. *)
Local Ltac both_arguments :=
  lazymatch goal with |- context [in_any_order ?n ?us ?f ?k] =>
    let head := eval hnf in us in
    let args := lazymatch head with ?x :: ?tail =>
         let rest := eval hnf in tail in
         lazymatch rest with ?y :: ?endargs => constr:([x;y]) end end in
    change us with args;
    assert (Order : n mod 2 = 0 \/ n mod 2 = 1)
      by (pose proof (Nat.mod_upper_bound n 2 ltac:(discriminate)); lia);
    unfold in_any_order;
    cbn [map List.length NativeCxxOperands.indexed NativeCxxOperands.ordered];
    destruct Order as [-> | ->]; cbn [NativeCxxOperands.taken_out]
  end.

Definition after_variables a index key frame t ty factors kind cur tail cont ret q :=
  run_statement kind cur (("term",LObj (RClass C_Term) q) :: registration_at a index key frame t ty factors)
    (coefficient tail) cont (fun c : control => Leave (ret c)).
Definition vars_call a index key (k : command) :=
  Invoke 137 [RLoc (vars a); RMove key; RLoc index] (fun _ => k).

Lemma variable_emplace : forall E a index key frame t ty factors kind cur tail cont ret q K s,
  let c := term_live a index key frame t ty factors (variable_tail kind cur tail cont) ret q in
  let next := after_variables a index key frame t ty factors kind cur tail cont ret q in
  goes E NativeUnrRun.kernel_enter NativeUnrRun.kernel_open [] (Running c K s)
    (Running (vars_call a index key next) K s).
Proof.
  intros.
  next_command.
  refine (goes_step _ _ _ _ (Action Control) _ _ [] _ (goes_here _ _ _ _)).
  intros pick. cbn [step NativeUnrMachine.perform].
  assert (Mark : NativeUnrMarks.table_here NativeUnrRun.kernel_marks division_scope (EId "variables_" []) = true)
    by (vm_compute; reflexivity).
  rewrite Mark. both_arguments; reflexivity.
Qed.

Definition with_bound a index key frame t ty factors kind cur tail cont ret q n :=
  run_statement kind cur (selector_inputs a index key frame t ty factors q (at_cell n))
    (SSeq single_bound tail) cont (fun c : control => Leave (Leave (ret c))).
Definition single_call n index (k : command) :=
  Invoke 137 [RLoc (terms n); RLoc index; RVal (V_wide 1)] (fun _ => k).

Lemma single_emplace : forall E a index key frame t ty factors kind cur tail cont ret q K M n,
  let c := after_variables a index key frame t ty factors kind cur tail cont ret q in
  let h := with_bound a index key frame t ty factors kind cur tail cont ret q n in
  let s := born (enc_expression [] 0) (State M n) in
  goes E NativeUnrRun.kernel_enter NativeUnrRun.kernel_open [] (Running c K (State M n))
    (Running (single_call n index h) (Automatic n :: K) (tick s)).
Proof.
  intros. next_command. apply goes_begin. next_command.
  refine (goes_step _ _ _ _ Tick _ _ [] _ (goes_here _ _ _ _)).
  intros pick. cbn [step NativeUnrMachine.perform next born].
  assert (Mark : NativeUnrMarks.table_here NativeUnrRun.kernel_marks division_scope
    (EMember (EId "single" []) "terms") = true)
    by (vm_compute; reflexivity).
  rewrite Mark. both_arguments; reflexivity.
Qed.

Definition bound_code a ty n (k : rv -> command) :=
  Invoke 455 [RLoc (at_cell a); RLoc (at_cell n); RLoc ty] k.
Lemma bound_call : forall E a index key frame t ty factors kind cur tail cont ret q n K s fields,
  fetch (memory s) (at_cell a) = Some (VObj C_Builder fields) ->
  let c := with_bound a index key frame t ty factors kind cur tail cont ret q n in
  exists k, goes E NativeUnrRun.kernel_enter NativeUnrRun.kernel_open [] (Running c K s)
    (Running (bound_code a ty n k) K s).
Proof.
  intros * Read c. eexists. next_command.
  refine (goes_step _ _ _ _ (Action Access) _ _ [] _ (goes_here _ _ _ _)).
  intros. cbn [step NativeUnrMachine.perform]. rewrite Read. reflexivity.
Qed.

Local Abbreviation row_need T := ([Row (i_key T) (i_value T)]).
Local Abbreviation saved_single n ix M :=
  ((n,Cell 1 (enc_expression [(ix,1%Z)] 0)) :: M).
Local Abbreviation empty_single n M :=
  ((n,Cell 0 (enc_expression [] 0)) :: M).
Local Abbreviation here E :=
  (arrives E NativeUnrRun.kernel_enter NativeUnrRun.kernel_open).

Lemma fill_single : forall E n ix M index,
  NativeCxxLogic.below n M -> fetch M index = Some (V_index ix) -> fits_index ix ->
  let p := terms n in
  let c := S (S n) in
  let s := State (empty_single n M) c in
  let args := [RLoc p; RLoc index; RVal (V_wide 1)] in
  let qs := [(c,0,row_need T_terms)] in
  match serve E c 0 (row_need T_terms) with
  | Some e => here E (Invoke 137 args) s qs (tick s) (Thrown e)
  | None => here E (Invoke 137 args) s qs (State (saved_single n ix M) (S c))
                (Normal (put_answer (stamped 1 p) 0 true))
  end.
Proof.
  intros E n ix M index Low Ix Fit p c s args qs.
  assert (Map : map_at T_terms [] 0 s p).
  { exists (enc_expression [] 0). split.
    - cbn [s p terms root member at_cell memory lookup]. rewrite Nat.eqb_refl. reflexivity.
    - split; [now left|reflexivity]. }
  assert (Own : own_object p).
  { split; [reflexivity|]. constructor; [eexists; reflexivity|constructor]. }
  assert (Read : fetch (memory s) index = Some (V_index ix)).
  { unfold s. cbn [memory]. rewrite NativeCxxLogic.fetch_there; [exact Ix|].
    exact (Nat.lt_neq _ _ (NativeCxxLogic.fetch_root _ _ _ _ Ix Low)). }
  assert (Calls : forall t r,
    here E (map_emplace kernel_layout natural_order p (V_index ix) (done (V_wide 1))) s qs t r ->
    here E (Invoke 137 args) s qs t r).
  { intros t r Put.
    pose proof (insert_entry "emplace" 137 (RLoc index) (RVal (V_wide 1))
      (or_introl (conj eq_refl eq_refl))) as Entry. unfold args.
    eapply invoke_table; [exact (Marks.table_entry_found _ _ _ _ Entry)|].
    unfold Text.table_program. rewrite Entry, Pos.eqb_refl.
    change (here E (Text.map_method kernel_layout (functors kernel_tables)
      "emplace" (RLoc p) [RLoc index; RVal (V_wide 1)]) s qs t r).
    unfold Text.map_method. cbn [located]. unfold Text.by_order.
    eapply arrives_next; [exact (as_map_arrives _ _ _ _ _ _ _ _ Map)|].
    cbn [fst i_order T_terms].
    eapply arrives_next; [exact (obtain_plain _ _ _ _ _ _ Read eq_refl eq_refl)|].
    eapply arrives_next; [apply arrives_done|exact Put]. }
  pose proof (emplace_arrives E NativeUnrRun.kernel_enter NativeUnrRun.kernel_open
    T_terms [] [] 0 s p ix (V_wide 1) (V_wide 1) Map Own eq_refl Fit eq_refl eq_refl
    0 false (conj (Nat.le_refl _) (conj (Forall_nil _) (Forall_nil _)))) as Put.
  cbv zeta in Put. change (next s) with c in Put.
  destruct (serve E c 0 (row_need T_terms)) as [e|]; apply Calls; [exact Put|].
  destruct Put as (N & Write & End).
  unfold assign in Write. cbn [s memory p terms root member at_cell lookup] in Write.
  rewrite Nat.eqb_refl in Write.
  injection Write as <-. cbn [update] in End. rewrite Nat.eqb_refl in End. exact End.
Qed.

Definition at_bound E a ty n ix M K k :=
  let c := S (S n) in
  match serve E c 0 (row_need T_terms) with
  | Some e => Unwound e (Automatic n :: K) (State (empty_single n M) (S c))
  | None => Running (bound_code a ty n k) (Automatic n :: K) (State (saved_single n ix M) (S c))
  end.

Theorem single_to_bound : forall E a index key frame t ty factors kind cur tail cont ret q K M n ix fields,
  NativeCxxLogic.below n M -> fetch M index = Some (V_index ix) -> fits_index ix ->
  fetch M (at_cell a) = Some (VObj C_Builder fields) ->
  let c := after_variables a index key frame t ty factors kind cur tail cont ret q in
  exists k,
  goes E NativeUnrRun.kernel_enter NativeUnrRun.kernel_open [(S (S n),0,row_need T_terms)]
    (Running c K (State M n)) (at_bound E a ty n ix M K k).
Proof.
  intros * Low Ix Fit Builder c.
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Builder Low) as Below.
  assert (Read : fetch (saved_single n ix M) (at_cell a) = Some (VObj C_Builder fields)).
  { rewrite NativeCxxLogic.fetch_there; [exact Builder|exact (Nat.lt_neq _ _ Below)]. }
  destruct (bound_call E a index key frame t ty factors kind cur tail cont ret q n
    (Automatic n :: K) (State (saved_single n ix M) (S (S (S n)))) fields Read) as (k & Next).
  exists k. refine (goes_on _ _ _ [] _ _ _ _
    (single_emplace E a index key frame t ty factors kind cur tail cont ret q K M n) _).
  pose proof (fill_single E n ix M index Low Ix Fit) as Step.
  set (run := with_bound a index key frame t ty factors kind cur tail cont ret q n).
  unfold at_bound. cbv zeta in Step |- *.
  destruct (serve E (S (S n)) 0 (row_need T_terms)) as [e|].
  - exact (Step (fun _ => run) (Automatic n :: K)).
  - exact (goes_on _ _ _ _ _ _ _ _ (Step (fun _ => run) (Automatic n :: K)) Next).
Qed.

(* A source key and index for variables_ are automatics of the caller.
   Use their actual names and contents when entering the comparison
   walk. The member moves the key only after a grant. *)
Lemma variable_search : forall E C M c B m method j cq gq t vt w s u a addr index g k K,
  let key := at_cell addr in let kv := enc_typed w s u in
  let ks := Auto key in let vs := Auto index in
  let p := vars a in
  let h0 := HStore (State C c) (State M c) (State B m) method j in
  let x := TRunning (TCall false T_variables 137
    [HLoc (Slot (at_cell cq)); HMove ks; HLoc vs] k) K h0 in
  let X := eq (Some kv) in
  let R := NativeUnrTableInsertCalls.insert_stop E T_variables M c B m method j ks X cq gq t
    (HMove ks) (HLoc vs) TReturn (TCaller k :: K) in
  table_in B cq gq t -> (depth t < 2 ^ 28)%Z -> rows t = map var_row vt ->
  every Keys.key_fits (map key_of vt) -> Keys.key_fits (w,s,u) ->
  NativeCxxLogic.below c M -> fetch M key = Some kv ->
  map_at T_variables (rows t) g (State M c) p ->
  exists ms y, R ms y /\ picked_walk E ks t M p key g c x ms y /\
  exists pre ns r d, ms = pre ++ noting ns /\ search_result ks X t pre r /\
    (ns = [] /\ table_clock y = Some d \/ exists ds denial, ns = [Acquired d ds denial]) /\
    search_leads E ks t M p key g c pre r d.
Proof.
  intros E C M c B m method j cq gq t vt w s u a addr index g k K key kv ks vs p h0 x X R
    Table Depth Rows Fit Key Low Read Map.
  assert (Names : map fst (rows t) = map Keys.enc_key (map key_of vt))
    by (rewrite Rows; apply Keys.var_rows_keys).
  assert (Both : key_at_both h0 ks M key).
  { exists (w,s,u). exact (conj Key (conj Read Read)). }
  pose proof (entry_table_keys T_variables h0 ks t M p key g plain_shown (rows t)
    (map key_of vt) Both Low (proj1 (proj2 Table)) (proj2 (shown_plain B t (rows t)) eq_refl)
    Map Names Fit) as Data.
  pose proof (NativeUnrTableInsertCalls.insert_called E T_variables (State C c) M c B m method j ks X
    cq gq t (HMove ks) (HLoc vs) "emplace" 137 k K (or_introl (conj eq_refl eq_refl))
    (fun _ => ex_intro _ vs (or_introl eq_refl)) ltac:(discriminate) ltac:(discriminate)
    Table Depth (or_intror eq_refl) (NativeCxxLogic.fetch_root _ _ _ _ Read Low) (fun _ => eq_sym Read)) as Run.
  pose proof (searching_insert E T_variables x (State C c) M c B m method j ks X cq gq t
    (HMove ks) (HLoc vs) TReturn (TCaller k :: K) M p key g eq_refl eq_refl Data Run) as Search.
  destruct (finish_insert E T_variables x h0 ks X t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Search (fun v Same => eq_trans Read Same)) as (ms & y & Stop & Walk).
  exists ms,y. split; [exact Stop|]. split; [exact Walk|].
  destruct (insert_outcome _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Stop)
    as (pre & ns & r & d & -> & Res & Fin).
  exists pre,ns,r,d. split; [reflexivity|]. split; [exact Res|]. split; [exact Fin|].
  refine (picked_source E T_variables h0 ks X t _ _ _ _ _ x pre ns y r d
    Data I _ eq_refl Res Walk Fin).
  exact (proj2 (proj1 (NoDup_cons_iff _ _) (proj1 (proj2 (proj2 Table))))).
Qed.

(* No projection of a variable row is used as a substitute for the
   division table or for the registration vector in system_. *)
Definition recorded a addr t kv ix M N :=
  N = M \/ exists P j,
    assign false M (at_cell addr) (moved_from kv) = Some P /\
    assign true P (vars a) (map_value T_variables (insert_at j (kv,V_index ix) (rows t))) = Some N.

Lemma moved_key : forall M a addr i kv ix fields,
  fetch M (at_cell a) = Some (VObj C_Builder fields) ->
  fetch M (at_cell addr) = Some (VObj C_TypedTerm kv) ->
  fetch M (at_cell i) = Some (V_index ix) ->
  exists P, assign false M (at_cell addr) (moved_from (VObj C_TypedTerm kv)) = Some P /\
    fetch P (at_cell i) = Some (V_index ix) /\ lookup a P = lookup a M.
Proof.
  intros * Builder Read Index.
  assert (Apart : a <> addr).
  { intros ->. rewrite Builder in Read. discriminate. }
  assert (Other : i <> addr).
  { intros ->. rewrite Index in Read. discriminate. }
  unfold fetch in Read. cbn [root at_cell] in Read.
  destruct (lookup addr M) as [[g v]|] eqn:Here; [|discriminate].
  injection Read as ->.
  pose proof (NativeCxxHeapLogic.assign_cell _ _ _ _ (moved_from (VObj C_TypedTerm kv)) Here) as Put.
  eexists. split; [exact Put|]. split.
  - unfold fetch in Index |- *. cbn [root at_cell].
    rewrite (NativeUnrBufferEvidence.assign_spares _ _ _ _ _ i Put Other). exact Index.
  - exact (NativeUnrBufferEvidence.assign_spares _ _ _ _ _ a Put Apart).
Qed.

(* Carry the result of the actual search into row construction. Only
   granting a miss runs the second consultation. The returned iterator
   has the new generation, while a hit keeps the original one. *)
Definition variable_result E M a addr t kv ix g (res : ending (nat * bool)) d extra N f r :=
  match res with
  | Thrown e => extra = [] /\ N = M /\ f = d /\ r = Thrown e
  | Normal (j,true) => extra = [] /\ N = M /\ f = d /\
      r = Normal (put_answer (stamped g (vars a)) j false)
  | Normal (j,false) =>
      extra = [(d,0,row_need T_variables)] /\
      match serve E d 0 (row_need T_variables) with
      | Some e => N = M /\ f = S d /\ r = Thrown e
      | None => f = S d + digits (List.length (rows t)) /\
          r = Normal (put_answer (stamped (S g) (vars a)) j true) /\
          exists P, assign false M (at_cell addr) (moved_from kv) = Some P /\
            assign true P (vars a) (map_value T_variables (insert_at j (kv,V_index ix) (rows t))) = Some N
      end
  end.

Lemma result_writes : forall E M a addr t kv ix g res d extra N f r,
  variable_result E M a addr t kv ix g res d extra N f r ->
  recorded a addr t kv ix M N.
Proof.
  intros E M a addr t kv ix g [[j [|]]|e] d extra N f r.
  - intros (_ & Same & _). now left.
  - intros [_ Put]. destruct (serve E d 0 (row_need T_variables)).
    + left. exact (proj1 Put).
    + destruct Put as (_ & _ & P & Move & Store).
      right. exists P,j. exact (conj Move Store).
  - intros (_ & Same & _). now left.
Qed.

(* The comparator traversal and the second consultation of a granted
   miss use the same policy. Keep both pieces for the scheduled host. *)
Definition variable_turns E policy M key t kv (res : ending (nat * bool)) d f :=
  forall (j : nat) P, res = Normal (j,false) -> serve E d 0 (row_need T_variables) = None ->
    assign false M key (moved_from kv) = Some P ->
    settles (turning E policy) (List.length (rows t)) (State P (S d)) (State P f).

(* The comparison trace is the one selected on this execution. On a
   miss the key is moved only after serving the row request. A refusal
   or a comparator exception preserves the input heap exactly. *)
Theorem variables_policy : forall E M c a addr i ix fields w s u t g ks X ms res d base,
  let p := vars a in let key := at_cell addr in let kv := enc_typed w s u in
  let order := key_order C_TypedTermOrder in
  fetch M (at_cell a) = Some (VObj C_Builder fields) ->
  fetch M key = Some kv -> fetch M (at_cell i) = Some (V_index ix) -> fits_index ix ->
  map_at T_variables (rows t) g (State M c) p ->
  search_result ks X t ms res -> search_leads E ks t M p key g c ms res d ->
  exists policy qs last tail N f r,
    let trace := search_trace E M (List.length (cells t)) p key g c qs last d in
    let requests := request_suffix trace tail in
    outside c f base policy /\ c <= f /\ script ks (cells t) ms qs last /\
    taken_script E policy M (List.length (cells t)) p key g c qs last d /\
    variable_turns E policy M key t kv res d f /\
    variable_result E M a addr t kv ix g res d tail N f r /\
    (forall rs, requests rs -> NativeUnrTableStack.charged E r rs) /\
    reports (turning E policy) (Invoke 137 [RLoc p; RMove key; RLoc (at_cell i)])
      (State M c) requests (State N f) r.
Proof.
  intros E M c a addr i ix fields w s u t g ks X ms res d base p key kv order
    Builder Read Index Fit Map Search (qs & last & Script & Le & Pick).
  set (trace := search_trace E M (List.length (cells t)) p key g c qs last d).
  assert (Given : key_given T_variables kv (RMove key) (State M c) (RMove key) key (State M c)).
  { split; [exact (conj Read (conj eq_refl eq_refl))|repeat split; reflexivity]. }
  assert (Call : forall policy tail N f r,
      reports (turning E policy) (find_row order p (RLoc key) (List.length (cells t)))
        (State M c) trace (State M d) res ->
      (match res with
       | Normal (j,b) => here (turning E policy)
           (library_put T_variables order p (RMove key) (obtain (RLoc (at_cell i))) (rows t) j b)
           (State M d) tail (State N f) r
       | Thrown e => tail = [] /\ State N f = State M d /\ r = Thrown e
       end) ->
      reports (turning E policy) (Invoke 137 [RLoc p; RMove key; RLoc (at_cell i)])
        (State M c) (request_suffix trace tail) (State N f) r).
  { intros policy tail N f r Find End.
    eapply (reports_insert (turning E policy) T_variables C_TypedTermOrder (rows t) g (State M c) p
      "emplace" 137 _ _ kv _ _ _ trace _ res _ (State N f));
      [left;split;reflexivity|reflexivity|exact Map|exact Given|reflexivity| |exact End].
    rewrite NativeUnrTableInsert.rows_cells. exact Find. }
  destruct res as [[j [|]]|e].
  - destruct (Pick base) as (policy & Out & Use).
    exists policy,qs,last,[],M,d,(Normal (put_answer (stamped g p) j false)).
    split; [exact Out|]. split; [exact Le|]. split; [exact Script|].
    split; [exact (proj1 (Use policy (fun _ _ => eq_refl)))|]. split; [intros z P Bad; discriminate|].
    split; [repeat split; reflexivity|].
    split; [intros rs _ err Bad; discriminate|].
    apply Call; [exact (proj2 (Use policy (fun _ _ => eq_refl)))|].
    exact (library_put_there _ _ _ T_variables order p (RMove key) (obtain (RLoc (at_cell i)))
      (rows t) j g (State M d) (map_clock _ _ _ _ _ d Map)).
  - set (cost := row_need T_variables).
    destruct (serve E d 0 cost) as [e|] eqn:Serve.
    + destruct (Pick base) as (policy & Out & Use).
      exists policy,qs,last,[(d,0,cost)],M,(S d),(Thrown e).
      split; [intros z Z; apply Out; lia|]. split; [lia|]. split; [exact Script|].
      split; [exact (proj1 (Use policy (fun _ _ => eq_refl)))|]. split.
      { intros z P _ Grant. fold cost in Grant. rewrite Serve in Grant. discriminate. }
      split.
      { unfold variable_result. fold cost. rewrite Serve. repeat split; reflexivity. }
      split.
      * intros rs (first & _ & ->) exception Eq Storage. injection Eq as <-.
        exists d,0,cost. split; [apply in_or_app; right; now left|exact Serve].
      * apply Call; [exact (proj2 (Use policy (fun _ _ => eq_refl)))|].
        exact (library_put_refused (turning E policy) _ _ T_variables order p (RMove key)
          (obtain (RLoc (at_cell i))) (rows t) j (State M d) e Serve).
    + destruct (moved_key M a addr i _ ix fields Builder Read Index) as (P & Move & Value & Same).
      set (after := S d + digits (List.length (rows t))).
      destruct (NativeUnrTableTurns.quiet_digits E (List.length (rows t)) P (S d) base)
        as (quiet & Outer & Quiet).
      destruct (Pick quiet) as (policy & Out & Use).
      assert (St : settles (turning E policy) (List.length (rows t)) (State P (S d)) (State P after)).
      { apply Quiet. intros z R. apply Out. lia. }
      assert (At : map_at T_variables (rows t) g (State P (S d)) p).
      { destruct Map as (v & Look & Rest). exists v. split; [|exact Rest].
        change (lookup a P = Some (Cell g v)). now rewrite Same. }
      assert (Own : own_object p).
      { split; [reflexivity|]. constructor; [eexists; reflexivity|constructor]. }
      destruct (library_rest_arrives (turning E policy) NativeUnrRun.kernel_enter NativeUnrRun.kernel_open
        T_variables order p (rows t) g (State P (S d)) j (kv,V_index ix) (State P after) At Own St)
        as (N & Put & _ & Rest).
      exists policy,qs,last,[(d,0,cost)],N,after,(Normal (put_answer (stamped (S g) p) j true)).
      split; [intros z Z; unfold after in Z; rewrite Out,Outer by lia; reflexivity|].
      split; [unfold after;lia|]. split; [exact Script|].
      split; [exact (proj1 (Use policy (fun _ _ => eq_refl)))|]. split.
      { intros z R _ _ Store. change (assign false M key (moved_from kv) = Some P) in Move. rewrite Move in Store. injection Store as <-. exact St. }
      split.
      { unfold variable_result. fold cost. rewrite Serve. repeat split; try reflexivity.
        exists P. exact (conj Move Put). }
      split; [intros rs _ err Bad; discriminate|].
      apply Call; [exact (proj2 (Use policy (fun _ _ => eq_refl)))|].
      eapply (library_put_granted (turning E policy) _ _ T_variables order p (RMove key)
        (obtain (RLoc (at_cell i))) (rows t) j (State M d) [] _ _ Serve).
      eapply arrives_next; [|exact Rest].
      eapply (library_row_moved _ _ _ T_variables key w s u _ (V_index ix) (State M (S d)) P eq_refl Read Move).
      * exact (obtain_plain _ _ _ (State P (S d)) (at_cell i) (V_index ix) Value eq_refl eq_refl).
      * exact (coerce_int (KU 32) _ (index_kind ix Fit)).
  - destruct (Pick base) as (policy & Out & Use).
    exists policy,qs,last,[],M,d,(Thrown e).
    split; [exact Out|]. split; [exact Le|]. split; [exact Script|].
    split; [exact (proj1 (Use policy (fun _ _ => eq_refl)))|]. split; [intros z P Bad; discriminate|].
    split; [repeat split; reflexivity|].
    split; [intros rs Cost; exact (charged_refusal _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Search Script Cost)|].
    apply Call; [exact (proj2 (Use policy (fun _ _ => eq_refl)))|repeat split; reflexivity].
Qed.

Theorem variables_report : forall E M c a addr i ix fields w s u t g ks X ms res d base,
  let p := vars a in let key := at_cell addr in let kv := enc_typed w s u in
  let order := key_order C_TypedTermOrder in
  fetch M (at_cell a) = Some (VObj C_Builder fields) ->
  fetch M key = Some kv -> fetch M (at_cell i) = Some (V_index ix) -> fits_index ix ->
  map_at T_variables (rows t) g (State M c) p ->
  search_result ks X t ms res -> search_leads E ks t M p key g c ms res d ->
  exists policy qs last tail N f r,
    let trace := search_trace E M (List.length (cells t)) p key g c qs last d in
    let requests := request_suffix trace tail in
    outside c f base policy /\ c <= f /\ script ks (cells t) ms qs last /\
    variable_result E M a addr t kv ix g res d tail N f r /\
    (forall rs, requests rs -> NativeUnrTableStack.charged E r rs) /\
    reports (turning E policy) (Invoke 137 [RLoc p; RMove key; RLoc (at_cell i)])
      (State M c) requests (State N f) r.
Proof.
  intros E M c a addr i ix fields w s u t g ks X ms res d base p key kv order
    Builder Read Index Fit Map Search Leads.
  destruct (variables_policy E M c a addr i ix fields w s u t g ks X ms res d base
    Builder Read Index Fit Map Search Leads)
    as (policy & qs & last & tail & N & f & r & Out & Earlier & Script & _ & _ & Rest).
  exists policy,qs,last,tail,N,f,r. exact (conj Out (conj Earlier (conj Script Rest))).
Qed.

Lemma recording_frame : forall M N a addr t kv ix c fields,
  recorded a addr t (VObj C_TypedTerm kv) ix M N -> NativeCxxLogic.below c M ->
  fetch M (at_cell a) = Some (VObj C_Builder fields) ->
  fetch M (at_cell addr) = Some (VObj C_TypedTerm kv) ->
  NativeCxxLogic.below c N /\ (exists fs, fetch N (at_cell a) = Some (VObj C_Builder fs)) /\
  (forall z, z <> a -> z <> addr -> fetch N (at_cell z) = fetch M (at_cell z)) /\
  (forall p, root p = a -> version p = None ->
    NativeKernelProjectionApart.divergent [PField F_variables_] (NativeCxxValue.path p) = true ->
    fetch N p = fetch M p).
Proof.
  intros * [->|(P & j & Move & Put)] Low Builder Key.
  - split; [exact Low|]. split; [eexists;exact Builder|]. split; reflexivity.
  - assert (Apart : a <> addr).
    { intros ->. rewrite Builder in Key. discriminate. }
    pose proof (NativeUnrBufferEvidence.assign_spares _ _ _ _ _ a Move Apart) as Same.
    assert (Spare : forall z, z <> a -> z <> addr -> fetch N (at_cell z) = fetch M (at_cell z)).
    { intros z A B. unfold fetch. cbn [root at_cell].
      rewrite (NativeUnrBufferEvidence.assign_spares _ _ _ _ _ z Put A).
      now rewrite (NativeUnrBufferEvidence.assign_spares _ _ _ _ _ z Move B). }
    unfold assign in Put. change (root (vars a)) with a in Put.
    destruct (lookup a P) as [[g v]|] eqn:Here; [|discriminate].
    unfold fetch in Builder. cbn [root at_cell] in Builder.
    rewrite <- Same in Builder. injection Builder as ->.
    destruct (path_set _ _ _) as [new|] eqn:At; [|discriminate].
    injection Put as <-.
    split; [exact (NativeCxxHeapLogic.below_update _ _ _ _
      (NativeCxxHeapLogic.below_assign _ _ _ _ _ Low Move))|]. split.
    + change (NativeCxxValue.path (vars a)) with [PField F_variables_] in At.
      cbn [path_set contents step_get step_set] in At.
      destruct (field_get _ _); [|discriminate].
      destruct (field_set _ _ _); [|discriminate]. injection At as <-.
      eexists. eapply NativeCxxHeapLogic.fetch_cell.
      exact (NativeCxxHeapLogic.lookup_update_same _ _ _ _ Here).
    + split; [exact Spare|]. intros p Root Version ApartPath.
      unfold fetch, current. rewrite Root, (NativeCxxHeapLogic.lookup_update_same _ _ _ _ Here), <- Same, Version.
      exact (NativeKernelProjectionApart.path_write_frame _ _ _ _ At _ ApartPath).
Qed.

(* The same successful vector append can bound the variable table
   too. A new variable row consumes one registration, a hit or an
   exception consumes none. This is independent of the physical shape
   and, with registered_depth, supplies the depth for a later insert. *)
Definition variable_count a t M N :=
  exists rs, fetch N (vars a) = Some (map_value T_variables rs) /\
    List.length rs <= S (List.length (rows t)) /\
    forall t' k, rows t' = rs -> registered a t M (S k) -> registered a t' N k.

Lemma recorded_count : forall M N a addr t kv ix c fields,
  recorded a addr t (VObj C_TypedTerm kv) ix M N -> NativeCxxLogic.below c M ->
  fetch M (at_cell a) = Some (VObj C_Builder fields) ->
  fetch M (at_cell addr) = Some (VObj C_TypedTerm kv) ->
  fetch M (vars a) = Some (map_value T_variables (rows t)) ->
  variable_count a t M N.
Proof.
  intros * Update Low Builder Key Map.
  destruct (recording_frame _ _ _ _ _ _ _ _ _ Update Low Builder Key) as (_ & _ & _ & Same).
  assert (Kept : forall rs, fetch N (vars a) = Some (map_value T_variables rs) ->
      List.length rs <= S (List.length (rows t)) -> variable_count a t M N).
  { intros rs Read Len. exists rs. split; [exact Read|]. split; [exact Len|].
    intros t' k Rows (xs & Vars & Count & Bound). exists xs.
    split; [rewrite Same; [exact Vars|reflexivity|reflexivity|reflexivity]|].
    split; [rewrite Rows; lia|exact Bound]. }
  destruct Update as [->|(P & j & _ & Put)].
  - exact (Kept _ Map (Nat.le_succ_diag_r _)).
  - eapply Kept.
    + unfold assign in Put. unfold fetch.
      destruct (lookup _ P) as [cl|] eqn:Here; [|discriminate].
      destruct (current _ cl); [|discriminate].
      destruct (path_set _ _ _) as [w|] eqn:At; [|discriminate].
      injection Put as <-. rewrite (NativeCxxHeapLogic.lookup_update_same _ _ _ _ Here).
      eapply NativeKernelLinearMembers.path_get_set; [|exact At].
      constructor; [eexists; reflexivity|constructor].
    + apply Nat.eq_le_incl. exact (Permutation_length (NativeKernelOrderedTableHeights.insert_at_perm _ _ _ _)).
Qed.

Definition retained a t pending b v M :=
  registered a t M (S pending) /\ fetch M (at_cell b) = Some v /\
  fetch M (divisions_field a) = Some (map_value T_divisions (rows t)).

Lemma retained_fresh : forall a t pending b v M n cl,
  NativeCxxLogic.below n M -> retained a t pending b v M ->
  retained a t pending b v ((n,cl) :: M).
Proof.
  intros * Low (Count & Term & Map).
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Map Low) as A.
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Term Low) as B.
  split; [exact (registered_fresh _ _ _ _ _ _ A Count)|].
  split; rewrite NativeCxxLogic.fetch_there; try assumption; apply Nat.lt_neq; assumption.
Qed.

Lemma recording_keeps : forall M N a addr i ix b v w s u t c f tree pending fields,
  recorded a addr t (enc_typed w s u) ix M N -> NativeCxxLogic.below c M -> c <= f ->
  fetch M (at_cell a) = Some (VObj C_Builder fields) ->
  fetch M (at_cell addr) = Some (enc_typed w s u) ->
  fetch M (at_cell i) = Some (V_index ix) ->
  retained a tree pending b (VObj C_Term v) M ->
  NativeCxxLogic.below f N /\ (exists fs, fetch N (at_cell a) = Some (VObj C_Builder fs)) /\
  fetch N (at_cell i) = Some (V_index ix) /\ retained a tree pending b (VObj C_Term v) N.
Proof.
  intros * Put Low Le Builder Key Index ((xs & Vars & Count) & Term & Map).
  destruct (recording_frame _ _ _ _ _ _ _ _ _ Put Low Builder Key) as (Bound & Keep & Spare & Other).
  split; [exact (NativeCxxLogic.below_later _ _ _ Bound Le)|].
  split; [exact Keep|]. split.
  - rewrite Spare; [exact Index|intros ->; congruence|intros ->; rewrite Key in Index; discriminate].
  - split.
    + exists xs. rewrite Other; [exact (conj Vars Count)|reflexivity|reflexivity|reflexivity].
    + split.
      * rewrite Spare; [exact Term|intros ->; rewrite Builder in Term; discriminate
                       |intros ->; rewrite Key in Term; discriminate].
      * rewrite Other; [exact Map|reflexivity|reflexivity|reflexivity].
Qed.

Lemma retained_link : forall i area old gq t dt g sigma own h cmd K M n a pending b v,
  receiver area = divisions_field a ->
  linked area old gq t dt g -> retained a t pending b v M ->
  client_at i (at_host i sigma own h cmd K) (sigma,Running cmd K (State M n)) ->
  exists g', linked area h gq t dt g'.
Proof.
  intros * Eq (Table & Nodes & Rows & Fit & _ & Own) (_ & _ & Map) Client.
  rewrite <- Eq in Map.
  destruct (NativeUnrTableStable.current_map T_divisions (rows t) (State M n) (receiver area)
    (proj1 Own)) as [[g' Now]|Lost]; [|contradiction].
  exists g'. split; [exact Table|]. split; [exact Nodes|]. split; [exact Rows|]. split; [exact Fit|].
  split; [|exact Own].
  pose proof (projected_view i sigma (fun _ => cmd) K own h M n (Normal (RVal VUnit)) Client) as End.
  destruct Client as (_ & (G & _ & _ & Tags) & _).
  exact (projected_map _ _ _ _ _ _ _ Now End (separate_map _ _ _ _ _ _ _ Tags Now Own)).
Qed.

Lemma changed_on_suffix : forall i pi sigma c K M n b v es tau f L H d,
  let start := (sigma,Running c K (State M n)) in
  let stop := (tau,Running f L (State H d)) in
  source i pi start es stop -> b < n -> fetch M (at_cell b) = Some v ->
  fetch H (at_cell b) <> Some v -> term_changed es b v H.
Proof.
  intros * Path Below Read Lost. split; [exact Lost|].
  assert (Test : forall e, {NativeUnrBufferEvidence.spares b e} + {~NativeUnrBufferEvidence.spares b e}).
  { intros [| |a|flag p w| | | | |]; try (left;exact I).
    - destruct (Nat.eq_dec b a); [right;now subst|left;assumption].
    - destruct (Nat.eq_dec b (root p)); [right;congruence|left;assumption]. }
  destruct (Forall_Exists_dec _ Test es) as [Safe|Touched].
  - pose proof (NativeUnrBufferEvidence.cell_course _ _ _ _ _ Path b M eq_refl Below Safe) as Same.
    change (lookup b H = lookup b M) in Same. apply False_ind. apply Lost.
    unfold fetch. cbn [root at_cell]. rewrite Same. exact Read.
  - apply Exists_exists in Touched as (e & In & Bad).
    destruct e as [| |a|flag p w| | | | |]; try (exfalso;exact (Bad I)).
    + destruct (Nat.eq_dec b a); [subst;now left|contradiction].
    + destruct (Nat.eq_dec b (root p)); [right;exists flag,p,w;auto|contradiction].
Qed.

Definition bound_input i origin pre base start b a op w s x y cq A B method j gq tree dt pending :=
  let v := enc_of_term (Syntax.Prim op w s [x;y]) in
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
      NativeUnrTableStable.damaging i (table_reply i base) start gap selecting
        T_divisions (rows tree) (divisions_field a)) \/
    (~registered a tree H (S pending) /\
      interrupts i (table_reply i base) start gap selecting a tree (S pending)) \/
    exists g, division_use i origin (pre ++ run) base rho own h N n F a p k fuel w s x y
      cq A B method j gq tree dt g pending.

(* Any remaining loss must happen after entering bound. Neither
   emplace, nor the key move, nor construction of single can supply the
   witness. The normal alternative still consumes the original Invoke 449. *)
Lemma bound_suffix : forall i origin pre base sigma own h M b cmd K a op w s x y
    cq A B method j gq tree dt pending prefix rho f L N n,
  let v := enc_of_term (Syntax.Prim op w s [x;y]) in
  let start := (sigma,Running cmd K (born v (State M b))) in
  let now := (rho,Running f L (State N n)) in
  owed i -> client_at i (at_host i sigma own h cmd K) start ->
  variable_input i origin pre base sigma M b cmd K a op w s x y cq A B method j gq tree dt pending ->
  source i (table_reply i base) start prefix now -> NativeCxxLogic.below n N ->
  retained a tree pending b v N ->
  bound_input i origin (pre ++ prefix) base now b a op w s x y cq A B method j gq tree dt pending.
Proof.
  intros i origin pre base sigma own h M b cmd K a op w s x y cq A B method j gq tree dt pending
    prefix rho f L N n v start now Ow Client Input Trace Low (Count & Read & Map).
  unfold bound_input.
  intros gap tau H d stack index key frame t ty factors single kind cur conversion result yes no cont ret
    fields factor fuel Path Factors Ty Builder Fuel Bound.
  pose proof (course_app _ _ _ _ _ _ _ _ _ _ _ Trace Path) as Full.
  destruct (Input (prefix ++ gap) tau H d stack index key frame t ty factors single kind cur
    conversion result yes no cont ret fields factor fuel Full Factors Ty Builder Fuel Bound)
    as [[[Lost _] Stop]|(cl & k & es & r & Look & Prim & Paid & Go & Through & End)].
  - left. split.
    + exact (changed_on_suffix _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path
        (NativeCxxLogic.fetch_root _ _ _ _ Read Low) Read Lost).
    + intros Gone. apply Stop. now apply in_or_app; right.
  - right. exists cl,k,es,r. split; [exact Look|]. split; [exact Prim|]. split; [exact Paid|].
    split; [exact Go|]. rewrite <- app_assoc, app_assoc with (l := prefix).
    split; [exact Through|]. intros held entry At.
    destruct Client as (_ & (G & Lead & _) & _).
    destruct (NativeUnrBufferEvidence.course_led _ _ _ _ _ Trace _ Lead) as [U Visit].
    assert (Live : ~ In (EndCell a) gap).
    { intros Gone.
      destruct (NativeUnrTableStable.retired_along _ _ _ _ _ Path _ a Ow Visit (or_introl Gone)) as [_ Dead].
      apply Dead. unfold fetch in Builder. cbn [root at_cell] in Builder.
      destruct (lookup a H) eqn:Here; [|discriminate].
      exact (in_map fst _ _ (NativeUnrBufferAgreement.lookup_in _ _ _ Here)). }
    pose proof (NativeCxxLogic.fetch_root _ _ _ _ Map Low) as Below.
    destruct (End held entry At) as [[Diff _]|[[Loss _]|Use]].
    + left. split; [exact Diff|].
      destruct (NativeUnrTableStable.current_map T_divisions (rows tree) (State N n)
        (divisions_field a) eq_refl) as [[g Now]|Bad]; [|contradiction].
      exact (NativeUnrTableStable.damage_course _ _ _ _ _ Path _ _ _ _ _ (State H d)
        eq_refl eq_refl Now eq_refl Below Live Diff).
    + right. left. split; [exact Loss|].
      exact (registration_path _ _ _ _ _ Path (State N n) (State H d) a tree (S pending)
        eq_refl eq_refl Below Live Count Loss).
    + right. right. exact Use.
Qed.

(* Start at the successful copy returned by registration_input.
   The variable table has its own physical state. The division table is
   carried by the existing linked evidence. Only future turns can change. *)
Theorem registration_to_bound : forall i origin pre base sigma own h M b K a idx addr frame t ty factors
    kind cur tail cont ret ix fields w s op x y cq A B method j gq tree dt g pending
    C D m action part slot_id root_id vars_tree vt resume stack,
  let u := Syntax.Prim op w s [x;y] in
  let v := enc_of_term u in
  let index := at_cell idx in let key := at_cell addr in let kv := enc_typed w s u in
  let live := term_live a index key frame t ty factors (variable_tail kind cur tail cont) ret in
  let initial := (sigma,Running (Begin v live) K (State M b)) in
  let area := Site (divisions_field a) cq A B method j in
  owed i -> source i (table_reply i base) origin pre initial ->
  client_at i (at_host i sigma own h (Begin v live) K) initial ->
  linked area h gq tree dt g -> registered a tree M (S pending) ->
  fetch M (at_cell a) = Some (VObj C_Builder fields) ->
  fetch M key = Some kv -> fetch M index = Some (V_index ix) -> fits_index ix ->
  Syntax.int_ty_ok w s = true -> NativeKernelTrees.term_fits x -> NativeKernelTrees.term_fits y ->
  (op = Syntax.OQuot \/ op = Syntax.ORem) ->
  table_in D slot_id root_id vars_tree -> (depth vars_tree < 2 ^ 28)%Z ->
  rows vars_tree = map var_row vt -> every Keys.key_fits (map key_of vt) ->
  fetch M (vars a) = Some (map_value T_variables (rows vars_tree)) ->
  let p := vars a in let c := S b in let L := (b,Cell 0 v) :: M in
  let F := Automatic b :: K in let call := live (at_cell b) in
  let start := (sigma,Running call F (State L c)) in
  let after := after_variables a index key frame t ty factors kind cur tail cont ret (at_cell b) in
  let prefix := pre ++ [BeginCell v] in
  let ks := Auto key in let vs := Auto index in
  let host := HStore (State C c) (State L c) (State D m) action part in
  let enter := TRunning (TCall false T_variables 137
    [HLoc (Slot (at_cell slot_id)); HMove ks; HLoc vs] resume) stack host in
  exists vg marks stop before notes res d policy qs last extra N f r es tau,
    let search := search_trace (actual i) L (List.length (cells vars_tree)) p key vg c qs last d in
    let returned := (tau,ends (fun _ : rv => after) F (State N f) r) in
    NativeUnrTableInsertCalls.insert_stop (actual i) T_variables L c D m action part ks (eq (Some kv))
      slot_id root_id vars_tree (HMove ks) (HLoc vs) TReturn (TCaller resume :: stack) marks stop /\
    picked_walk (actual i) ks vars_tree L p key vg c enter marks stop /\
    marks = before ++ noting notes /\ search_result ks (eq (Some kv)) vars_tree before res /\
    (notes = [] /\ table_clock stop = Some d \/ exists ds denial, notes = [Acquired d ds denial]) /\
    script ks (cells vars_tree) before qs last /\ outside c f base policy /\
    request_suffix search extra (requests es) /\ NativeUnrTableStack.charged (actual i) r (requests es) /\
    variable_result (actual i) L a addr vars_tree kv ix vg res d extra N f r /\
    variable_count a vars_tree M N /\ retained a tree pending b v N /\
    source i (table_reply i policy) start es returned /\
    through_call i origin (table_reply i policy) (prefix ++ es) returned /\
    match r with
    | Thrown e => storage_failure e = true -> caused (actual i) es e
    | Normal _ => exists k fs rho,
        let z := (rho,at_bound (actual i) a ty f ix N F k) in
        let pay := S (S f) in
        let rest := prefix ++ (es ++ fs) in
        requests fs = [(pay,0,row_need T_terms)] /\ source i (table_reply i policy) returned fs z /\
        through_call i origin (table_reply i policy) rest z /\
        match serve (actual i) pay 0 (row_need T_terms) with
        | Some e => caused (actual i) fs e /\ retained a tree pending b v (empty_single f N)
        | None =>
            retained a tree pending b v (saved_single f ix N) /\
            (forall held saved, client_at i
              (at_host i rho held saved (bound_code a ty f k) (Automatic f :: F)) z ->
              exists g', linked area saved gq tree dt g') /\
            bound_input i origin rest policy z b a op w s x y cq A B method j gq tree dt pending
        end
    end.
Proof.
  intros i origin pre base sigma own h M b K a idx addr frame t ty factors kind cur tail cont ret ix
    fields w s op x y cq A B method j gq tree dt g pending C D m action part slot_id root_id
    vars_tree vt resume stack u v index key kv live initial area Ow Prior Client Link Count
    Builder Read Index Fit OK X Y Ops Table Depth Rows Fitted Vars p c L F call start after
    prefix ks vs host enter.
  pose proof (running_below _ _ _ _ _ _ _ _ Client) as Old.
  destruct (declares_cell _ _ _ _ _ _ _ _ _ Client) as (Step & BeginStep & Seen).
  pose proof (running_below _ _ _ _ _ _ _ _ Seen) as Low.
  assert (Safe : forall q val, fetch M q = Some val -> fetch L q = Some val).
  { intros q val Get. unfold L. rewrite NativeCxxLogic.fetch_there; [exact Get|].
    exact (Nat.lt_neq _ _ (NativeCxxLogic.fetch_root _ _ _ _ Get Old)). }
  pose proof (Safe _ _ Builder) as Have.
  pose proof (Safe _ _ Read) as Key.
  pose proof (Safe _ _ Index) as Ix.
  pose proof (projected_view i sigma (fun _ => Begin v live) K own h M b (Normal (RVal VUnit)) Client) as View.
  assert (Tidy : NativeUnrBufferHost.tidy (actual i) own h).
  { destruct Client as ([_ Sh] & _). cbn [initial snd turn_number] in Sh. inversion Sh. assumption. }
  pose proof (linked_view _ _ _ _ _ _ _ _ _ Link Tidy View) as Map.
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Builder Old) as Below.
  assert (New : map_at T_divisions (rows tree) g (State L c) (divisions_field a)).
  { eapply fresh_map; [exact (Nat.lt_neq _ _ Below)|exact Map]. }
  pose proof (running_link i area _ _ _ _ _ _ _ _ _ _ L c Link Seen New) as Present.
  assert (Keep : retained a tree pending b v L).
  { split; [exact (registered_fresh _ _ _ _ _ _ Below Count)|]. split.
    - exact (NativeCxxLogic.fetch_here _ _ _ [] _).
    - exact (map_fetch _ _ _ _ _ New). }
  destruct (NativeUnrTableStable.current_map T_variables (rows vars_tree) (State L c) p eq_refl)
    as [[vg Placed]|Gone]; [|exact (False_rect _ (Gone (Safe _ _ Vars)))].
  assert (Fits : Keys.key_fits (w,s,u)).
  { pose proof (Keys.int_ty_ok_width _ _ OK) as Width.
    split; [exact Width|]. cbn [u NativeKernelTrees.term_fits every List.length].
    split; [exact Width|]. split; [vm_compute; reflexivity|exact (conj X (conj Y I))]. }
  destruct (variable_search (actual i) C L c D m action part slot_id root_id vars_tree vt w s u
    a addr index vg resume stack Table Depth Rows Fitted Fits Low Key Placed)
    as (marks & stop & End & Walk & before & notes & res & d & Split & Result & Done & Search).
  destruct (variables_report (actual i) L c a addr idx ix fields w s u vars_tree vg ks
    (eq (Some kv)) before res d base Have Key Ix Fit Placed Result Search)
    as (policy & qs & last & extra & N & f & r & Out & Le & Script & Change & Paid & Run).
  pose proof (result_writes _ _ _ _ _ _ _ _ _ _ _ _ _ _ Change) as Put.
  pose proof (variable_emplace (turning (actual i) policy) a index key frame t ty factors kind
    cur tail cont ret (at_cell b) F (State L c)) as ToCall.
  pose proof (silent_prefix _ _ _ _ _ ToCall (Run (fun _ => after) F)) as Whole.
  destruct (leads_course i (table_reply i policy) _ _ _ Whole sigma) as (es & tau & Path & Cost).
  destruct (recording_keeps _ _ _ _ _ _ b _ _ _ _ _ _ f _ pending _ Put Low Le Have Key Ix Keep)
    as (Bound & (new_fields & Updated) & Still & Stored).
  assert (Reached : source i (table_reply i policy) origin prefix start).
  { eapply course_app.
    - eapply (proj2 (proj2 (course_interval _ _ _ _ _ Prior ltac:(intros [Bad|Bad]; discriminate)))).
      intros z [_ Z]. unfold table_reply,reply_at. cbn [NativeCxxOrderBridge.turning turn].
      rewrite Out; [reflexivity|left; change (z < b) in Z; unfold c; lia].
    - econstructor; [exact (BeginStep _)|constructor]. }
  exists vg,marks,stop,before,notes,res,d,policy,qs,last,extra,N,f,r,es,tau.
  split; [exact End|]. split; [exact Walk|]. split; [exact Split|]. split; [exact Result|].
  split; [exact Done|]. split; [exact Script|]. split; [exact Out|]. split; [exact Cost|].
  split; [exact (Paid _ Cost)|]. split; [exact Change|]. split.
  { destruct (recorded_count _ _ _ _ _ _ _ _ _ Put Low Have Key (Safe _ _ Vars))
      as (rs & Next & Len & Transfer).
    exists rs. split; [exact Next|]. split; [exact Len|].
    intros tree' k Rows' Before. apply (Transfer _ _ Rows').
    exact (registered_fresh _ _ _ _ _ _ Below Before). }
  split; [exact Stored|]. split; [exact Path|].
  split.
  { apply keep_course; [eapply course_app; eassumption|destruct r; intros [Bad|Bad]; discriminate]. }
  destruct r as [value|err].
  2: { intros Storage. destruct (Paid _ Cost err eq_refl Storage) as (clock & j' & ns & In & Sv).
       exists clock,j',ns. exact (conj (asked_for _ _ _ _ In) Sv). }
  destruct (single_to_bound (turning (actual i) policy) a index key frame t ty factors kind
    cur tail cont ret (at_cell b) F N f ix new_fields Bound Still Fit Updated) as (k & Next).
  destruct (leads_course i (table_reply i policy) _ _ _ Next tau) as (fs & rho & Second & Cost2).
  exists k,fs,rho. split; [exact Cost2|]. split; [exact Second|].
  pose proof (course_app _ _ _ _ _ _ _ _ _ _ _ Path Second) as Both.
  split.
  { apply keep_course; [eapply course_app; eassumption|].
    unfold at_bound. destruct (serve _ _ _ _); intros [Bad|Bad]; discriminate. }
  unfold at_bound in *. cbv zeta in Both.
  change (serve (turning (actual i) policy) (S (S f)) 0 (row_need T_terms)) with
    (serve (actual i) (S (S f)) 0 (row_need T_terms)) in Both.
  destruct (serve (actual i) (S (S f)) 0 (row_need T_terms)) as [err|] eqn:Serve.
  - split; [|exact (retained_fresh _ _ _ _ _ _ _ _ Bound Stored)].
    exists (S (S f)),0,(row_need T_terms). split; [apply asked_for; rewrite Cost2; now left|exact Serve].
  - assert (Current : retained a tree pending b v (saved_single f ix N))
      by exact (retained_fresh _ _ _ _ _ _ _ _ Bound Stored).
    split; [exact Current|]. split.
    + intros held saved At. eapply retained_link; [reflexivity|exact Link|exact Current|exact At].
    + pose proof (selected_input i origin prefix policy sigma own (NativeUnrBufferClient.declared v h)
        M b call F a op w s x y cq A B method j gq tree dt g pending
        Ow Reached Seen Present (proj1 Keep) OK X Y Ops) as Input.
      eapply bound_suffix; [exact Ow|exact Seen|exact Input|exact Both| |exact Current].
      apply NativeCxxLogic.below_cons; [eapply NativeCxxLogic.below_later; [exact Bound|lia]|lia].
Qed.
