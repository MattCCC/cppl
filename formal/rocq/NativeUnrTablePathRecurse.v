(* Recursive Builder::variable, entered with the single rendered
   quotient from the fresh branch of Builder::define_division. *)
From Stdlib Require Import List String Bool ZArith Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxSemantics
  NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelInterface NativeKernelLinearState NativeKernelOrderedTable
  NativeUnrTarget NativeUnrMachine NativeUnrLibrary NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform
  NativeUnrKernelMembers NativeUnrPlatforms NativeUnrBufferMachine NativeUnrTableStored
  NativeUnrTableMachine NativeUnrTableTree NativeUnrTableLogic NativeUnrTableSearch NativeUnrTableAgreement
  NativeUnrTableCompared NativeUnrTablePickedPolicy NativeUnrTablePickedWalk NativeUnrTableCallbacks
  NativeUnrTablePickedDivisions NativeUnrTablePickedHost NativeUnrTableProjection NativeUnrTablePicks
  NativeUnrTableBuilder NativeUnrTableBirth NativeUnrTableArguments NativeUnrTableDepth NativeUnrTableRegistration
  NativeUnrTableRegistrationInput NativeUnrTableRegistrationFlow NativeUnrTableRegistrationBound
  NativeUnrTableRegistrationClient NativeUnrTableRegistrationConstrain NativeUnrTableRegistrationTerms
  NativeUnrTableRegistrationHost NativeUnrTableRegistrationPhysical NativeUnrTableRegistrationNext
  NativeUnrTableClientPath
  NativeUnrSpecialSource NativeUnrSpecialCode NativeUnrTableQuestions NativeUnrTableMembers
  NativeUnrTableInsertCalls NativeUnrTableParked NativeUnrTableSites NativeUnrTableCode NativeUnrTableTurns.
From CppL Require Syntax NativeCxxLogic NativeCxxHeapLogic NativeKernelLinear NativeKernelTrees NativeKernelValues
  NativeKernelLinearMembers
  NativeUnrBufferEndpoint NativeUnrBufferHost NativeUnrBufferEvidence NativeKernelLinearRanges
  NativeUnrBufferJoin NativeUnrBufferSteps NativeUnrBufferSource NativeUnrBufferClient
  NativeCxxOperands NativeUnrMarks NativeUnrRun NativeUnrRunWithin NativeUnrSource NativeUnrTableDispatch.
From CppL Require Import NativeUnrTablePathStep.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation host_walk := (walk NativeUnrBufferEndpoint.point event non_table_step).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.

Definition recursive_key :=
  SDecl (TyName "TypedTerm" []) "key"
    (IBrace [EId "type" []; ECall (EFunction 311) [EId "type" []; EId "factors" []]]).
Definition variable_method rest :=
  Func "Builder::variable" "kernel/src/linear.cpp" true "Builder" false false false []
    [Param (TyRef (TyConst (TyName "IntType" []))) "type";
     Param (TyRef (TyConst (TyName "std::vector" [TyName "Term" []]))) "factors"] [None;None]
    (TyName "std::expected" [TyName "std::uint32_t" []; TyName "CoreError" []]) []
    (Some (scope_prefix (SSeq recursive_key rest))).

Lemma variable_method_site : exists rest, kernel_function 443 = Some (variable_method rest).
Proof.
  let f := eval vm_compute in (kernel_function 443) in
  change (exists rest, f = Some (variable_method rest)). eexists. reflexivity.
Qed.

Definition variable_kind := ByValue (RExp (RInt (KU 32)) (RClass C_CoreError)).
Definition under_variable a ty factors rest :=
  NativeUnrSource.body_in kernel_names kernel_global kernel_layout kernel_tables
    NativeUnrRun.kernel_marks division_scope variable_kind (scope_prefix (SSeq recursive_key rest))
    [("factors",LRef (RVec (RClass C_Term)) factors);
     ("type",LRef (RClass C_IntType) ty); ("this",LRef RAny (at_cell a))].
Definition enter_variable a p w s x y rest :=
  NativeUnrLibrary.bind_reference kernel_layout (RClass C_IntType) (RLoc (NativeCxxValue.member p F_type))
    (fun ty => NativeUnrLibrary.bind_reference kernel_layout (RVec (RClass C_Term))
      (RVal (VInit [quotient_value w s x y])) (fun factors => under_variable a ty factors rest)) Return.

Lemma entered_variable : forall a p w s x y rest,
  kernel_function 443 = Some (variable_method rest) ->
  NativeUnrRun.kernel_enter 443 (recursive_args a p w s x y) = enter_variable a p w s x y rest.
Proof.
  intros * Decl.
  pose proof (NativeUnrRunWithin.entered_function _ _ 0%N (recursive_args a p w s x y) Decl) as Entry.
  cbn [NativeUnrMarks.variant] in Entry. rewrite Entry. reflexivity.
Qed.

(* The borrowed factors in Builder::value and the temporary factors in
   Builder::define_division share the body, but only the latter add a
   Leave to the return continuation. *)
Record variable_arguments := ArgumentsAt {
  type_ref : place;
  factors_ref : place;
  after_args : rv -> command
}.
Definition temporary p q :=
  ArgumentsAt (NativeCxxValue.member p F_type) (at_cell q) (fun v => Leave (Return v)).
Definition variable_body a arg rest :=
  under_variable a (type_ref arg) (factors_ref arg) rest (after_args arg).
Definition body_at_cell a p q rest := variable_body a (temporary p q) rest.
Definition vector_end E a p n w s x y k K M rest :=
  match serve E n 0 (vector_payment w s x y) with
  | Some err => Unwound err (Caller k :: K) (State M (S n))
  | None =>
      let N := born (singleton w s x y) (State M (S n)) in
      Running (body_at_cell a p (S n) rest) (Automatic (S n) :: Caller k :: K) N
  end.

Local Ltac next_cmd :=
  lazymatch goal with |- passage _ _ (Running ?cmd _ _) _ =>
    let c := eval hnf in cmd in change cmd with c end.

Lemma enter_singleton : forall E a p w s x y k K M n rest,
  kernel_function 443 = Some (variable_method rest) ->
  fetch M (NativeCxxValue.member p F_type) = Some (type_value w s) ->
  copying (quotient_value w s x y) = CopyOk ->
  passage E [(n,0,vector_payment w s x y)]
    (Running (Invoke 443 (recursive_args a p w s x y) k) K (State M n))
    (vector_end E a p n w s x y k K M rest).
Proof.
  intros * Site Get Copy. eapply pass_invoke; [reflexivity|].
  rewrite (entered_variable _ _ _ _ _ _ _ Site).
  next_cmd. eapply pass_peek; [exact Get|reflexivity|].
  next_cmd. rewrite NativeKernelValues.copying_vector. cbn [NativeKernelValues.copying_all].
  rewrite Copy. next_cmd.
  eapply pass_acquire. unfold vector_end, vector_payment, singleton. cbn [tick next memory].
  destruct (serve E n 0 (copy_needs (VVec (RClass C_Term) [quotient_value w s x y]))).
  - apply resting.
  - next_cmd. apply pass_begin. apply resting.
Qed.

Definition carrying i origin base history sigma own h c K M n
    a pending D m slot_id root_id vt cq gq tree dt g A B method j :=
  let here := (sigma,Running c K (State M n)) in
  through_call i origin (table_reply i base) history here /\
  client_at i (at_host i sigma own h c K) here /\
  linked (Site (divisions_field a) cq A B method j) h gq tree dt g /\
  registered a tree M pending /\ variable_link a M D m slot_id root_id vt.

Definition singleton_heap M n w s x y :=
  (S n,Cell 0 (singleton w s x y)) :: M.
Definition singleton_stack n k K := Automatic (S n) :: Caller k :: K.

(* If initialization already created the vector, binding the const
   reference installs its automatic without repeating the request. *)
Lemma enter_prepared : forall E a p w s x y k K M n rest,
  kernel_function 443 = Some (variable_method rest) ->
  fetch M (NativeCxxValue.member p F_type) = Some (type_value w s) ->
  passage E [] (Running (Invoke 443 (prepared_args a p w s x y) k) K (State M (S n)))
    (Running (body_at_cell a p (S n) rest) (singleton_stack n k K)
      (State (singleton_heap M n w s x y) (S (S n)))).
Proof.
  intros * Site Get. eapply pass_invoke; [reflexivity|].
  pose proof (NativeUnrRunWithin.entered_function _ _ 0%N (prepared_args a p w s x y) Site) as Entry.
  cbn [NativeUnrMarks.variant] in Entry. rewrite Entry.
  next_cmd. eapply pass_peek; [exact Get|reflexivity|].
  next_cmd. apply pass_begin. apply resting.
Qed.

(* A fresh vector has an address beyond every owned FrameBuffer.
   Remember this fact so that reading the whole vector at front()
   and size() cannot be a stray access. *)
Lemma singleton_client : forall i origin base history sigma own h p w s x y k K M n
    a pending D m slot_id root_id vt cq gq tree dt g A B method j rest (prepared : bool),
  let ty := NativeCxxValue.member p F_type in
  let args := if prepared then prepared_args a p w s x y else recursive_args a p w s x y in
  let call := Invoke 443 args k in let clock := if prepared then S n else n in
  carrying i origin base history sigma own h call K M clock a pending D m slot_id root_id vt
    cq gq tree dt g A B method j ->
  fetch M ty = Some (type_value w s) ->
  copying (quotient_value w s x y) = CopyOk ->
  kernel_function 443 = Some (variable_method rest) ->
  let paid := if prepared then None else serve (actual i) n 0 (vector_payment w s x y) in
  let cost := if prepared then [] else [(n,0,vector_payment w s x y)] in
  let start := at_host i sigma own h call K in
  exists es events saved,
    requests es = cost /\ requests events = requests es /\
    match paid with
    | Some err =>
        let target := (sigma,Unwound err (Caller k :: K) (State M (S n))) in
        let final := response_point (actual i) sigma own saved k (Caller k :: K) (Thrown err) 0 in
        host_walk start events final /\
        through_call i origin (table_reply i base) (history ++ es) target /\ client_at i final target
    | None =>
        let c := body_at_cell a p (S n) rest in let F := singleton_stack n k K in
        let N := singleton_heap M n w s x y in
        host_walk start events (at_host i sigma own saved c F) /\
        carrying i origin base (history ++ es) sigma own saved c F N (S (S n))
          a pending D m slot_id root_id vt cq gq tree dt g A B method j /\
        own (S n) = false /\ fetch N ty = Some (type_value w s)
    end.
Proof.
  intros * (Through & At & Link & Count & Table & Low & Vars) Get Copy Site paid cost start.
  assert (Text : passage (actual i) cost (Running call K (State M clock))
      (match paid with
       | Some err => Unwound err (Caller k :: K) (State M (S n))
       | None => Running (body_at_cell a p (S n) rest) (singleton_stack n k K)
           (State (singleton_heap M n w s x y) (S (S n)))
       end)).
  { unfold call,args,clock,paid,cost. destruct prepared.
    - exact (enter_prepared _ _ _ _ _ _ _ _ _ _ _ _ Site Get).
    - exact (enter_singleton _ _ _ _ _ _ _ _ _ _ _ _ Site Get Copy). }
  assert (Bound : clock <= S n) by (unfold clock; destruct prepared; lia).
  destruct paid as [err|].
  - destruct (client_progress i origin history base sigma own h call K M clock k
      (Caller k :: K) (State M (S n)) (Thrown err) _ Through At Text)
      as (es & events & saved & Cost & Price & Walk & Path & Seen).
    exists es,events,saved. split; [exact Cost|]. split; [now rewrite Cost|].
    exact (conj Walk (conj Path Seen)).
  - set (c := body_at_cell a p (S n) rest). set (F := singleton_stack n k K).
    set (N := singleton_heap M n w s x y).
    destruct (client_progress i origin history base sigma own h call K M clock (fun _ => c) F
      (State N (S (S n))) (Normal (RVal VUnit)) _ Through At Text)
      as (es & events & saved & Cost & Price & Walk & Path & Seen).
    exists es,events,saved. split; [exact Cost|]. split; [now rewrite Cost|]. split; [exact Walk|].
    pose proof (running_below _ _ _ _ _ _ _ _ At) as Below.
    assert (Earlier : a < clock) by exact (NativeCxxLogic.fetch_root _ _ _ _ Vars Below).
    pose proof (projected_view i sigma (fun _ => call) K own h M clock (Normal (RVal VUnit)) At) as View.
    assert (Tidy : NativeUnrBufferHost.tidy (actual i) own h)
      by (destruct At as ([_ Read] & _); inversion Read; assumption).
    pose proof (linked_view _ _ _ _ _ _ _ _ _ Link Tidy View) as Map.
    split.
    + split; [exact Path|]. split; [exact Seen|]. split.
      * eapply running_link with (c := c) (K := F) (M := N) (n := S (S n));
          [exact Link|exact Seen|].
        unfold N, singleton_heap. eapply fresh_map; [change (a <> S n); lia|exact Map].
      * split; [apply registered_fresh; [lia|exact Count]|].
        split; [exact Table|]. split; [exact Low|].
        unfold N, singleton_heap. rewrite NativeCxxLogic.fetch_there; [exact Vars|change (a <> S n); lia].
    + split.
      * destruct (own (S n)) eqn:Owned; [|reflexivity].
        pose proof (proj2 Tidy _ Owned) as Old.
        change (S n < next (view NativeUnrBufferSource.kernel_anatomy own h)) in Old.
        rewrite View in Old. cbn [next] in Old. lia.
      * unfold N, singleton_heap. rewrite NativeCxxLogic.fetch_there; [exact Get|].
        pose proof (NativeCxxLogic.fetch_root _ _ _ _ Get Below). lia.
Qed.

Local Abbreviation fuel_place a := (NativeCxxValue.member (at_cell a) F_fuel_).

Definition short_stack n K :=
  Destructor (Invoke 25 [RLoc (at_cell (S n))] (fun _ => Cleaned)) :: Automatic (S n) :: K.
Definition leave_scope finish n c :=
  Leave (quiet (close_scope n) (fun _ =>
    Leave (then_ (done c) (done CNext) (fun u =>
      NativeUnrSource.returned variable_kind u finish)))).
Definition after_frame n c :=
  leave_scope (fun v => Leave (Return v)) n c.
Definition variable_key a arg n rest :=
  run_statement variable_kind None
    [("frame",LObj (RClass 9%positive) (at_cell (S n)));
     ("factors",LRef (RVec (RClass C_Term)) (factors_ref arg));
     ("type",LRef (RClass C_IntType) (type_ref arg)); ("this",LRef RAny (at_cell a))]
    (SSeq recursive_key rest) (fun _ => done CNext) (leave_scope (after_args arg) n).
Definition key_code a p q := variable_key a (temporary p q).

Local Ltac head_command :=
  lazymatch goal with |- paired ?c ?K ?s ?last ?F ?u =>
    let cmd := eval hnf in c in change (paired cmd K s last F u)
  end.

Local Ltac control_step :=
  refine (paired_step _ _ _ (Action Control) _ _ _ _ _ _ _ _ eq_refl _);
    [split; [reflexivity|intros; split; first [exact I|reflexivity]]
    |intros E pick; reflexivity|].

Lemma scope_at : forall a M n r N arg rest K,
  a < n -> (Z.of_nat r < 4294967296)%Z -> fetch M (fuel_place a) = Some (enc_fuel r) ->
  took_level a M r N ->
  exists cmd,
    paired (variable_body a arg rest) K (State M n)
      cmd (short_stack n K) (frame_at a N n (has_level r)) /\
    match r with
    | 0 => exists fail, cmd = report_limit fail
    | S _ => cmd = variable_key a arg n rest
    end.
Proof.
  intros * Low Bound Read Store. eexists. split.
  head_command. eapply paired_peek; [exact Read|intros; discriminate|].
  head_command. refine (checked_scope a M n r N _ _ _ _ _ Low Bound Read Store _).
  head_command. apply paired_begin.
  control_step.
  head_command. eapply paired_load;
    [unfold fetch; cbn [born memory next root at_cell member lookup]; rewrite Nat.eqb_refl; reflexivity
    |reflexivity|intros; discriminate|].
  head_command. cbn [born memory next]. control_step.
  let f := eval vm_compute in (kernel_function 28) in
  let code := match f with Some ?fn => fn end in
  assert (Decl : kernel_function 28 = Some code) by (vm_compute; reflexivity);
  pose proof (NativeUnrRunWithin.entered_function _ _ 0%N [RLoc (at_cell (S n))] Decl) as Entry;
  cbn [NativeUnrMarks.variant] in Entry; rewrite Entry; clear Entry Decl.
  control_step.
  head_command. eapply paired_load;
    [unfold fetch; cbn [born memory next root at_cell member lookup]; rewrite Nat.eqb_refl; reflexivity
    |reflexivity|intros; discriminate|].
  control_step. control_step.
  apply paired_rest.
  destruct r as [|r]; [|reflexivity].
  eexists. unfold report_limit.
  lazymatch goal with |- ?x = ?y => let c := eval hnf in x in change (c = y) end.
  f_equal. lazymatch goal with |- ?x = ?y => let c := eval hnf in x in change (c = y) end.
  reflexivity.
Qed.

Lemma variable_scope : forall a M n r N p q rest K,
  a < n -> (Z.of_nat r < 4294967296)%Z -> fetch M (fuel_place a) = Some (enc_fuel r) ->
  took_level a M r N ->
  exists cmd,
    paired (body_at_cell a p q rest) K (State M n)
      cmd (short_stack n K) (frame_at a N n (has_level r)) /\
    match r with
    | 0 => exists fail, cmd = report_limit fail
    | S _ => cmd = key_code a p q n rest
    end.
Proof. intros. eapply scope_at; eassumption. Qed.

Lemma client_scope_at : forall i origin base history sigma own h arg rest K M n
    a pending D m slot_id root_id vt cq gq tree dt g A B method j r,
  let c := variable_body a arg rest in
  carrying i origin base history sigma own h c K M n a pending D m slot_id root_id vt
    cq gq tree dt g A B method j ->
  fetch M (fuel_place a) = Some (enc_fuel r) -> (Z.of_nat r < 4294967296)%Z ->
  exists N es saved cmd,
    let start := at_host i sigma own h c K in let F := short_stack n K in
    let u := frame_at a N n (has_level r) in
    took_level a M r N /\ requests es = [] /\ host_walk start es (at_host i sigma own saved cmd F) /\
    carrying i origin base (history ++ es) sigma own saved cmd F (memory u) (next u)
      a pending D m slot_id root_id vt cq gq tree dt g A B method j /\
    match r with
    | 0 => exists fail, cmd = report_limit fail
    | S _ => cmd = variable_key a arg n rest
    end.
Proof.
  intros * (Through & At & Link & Count & Table & Low & Vars) Read Small.
  pose proof (running_below _ _ _ _ _ _ _ _ At) as Below.
  assert (Earlier : a < n) by exact (NativeCxxLogic.fetch_root _ _ _ _ Vars Below).
  assert (Charge : exists N, took_level a M r N).
  { destruct r as [|r]; [exists M; reflexivity|].
    eapply NativeKernelLinearRanges.assign_fetched with (v := V_index (S r)).
    - repeat constructor.
    - eapply NativeCxxLogic.fetch_member; [exact Read|reflexivity]. }
  destruct Charge as [N Put].
  destruct (scope_at a M n r N arg rest K Earlier Small Read Put) as (cmd & Run & Next).
  destruct (Run i sigma own h At) as (es & saved & Cost & Walk & Steps & End).
  exists N,es,saved,cmd. split; [exact Put|]. split; [exact Cost|]. split; [exact Walk|].
  split; [|exact Next].
  split.
  { apply keep_course.
    - eapply course_app; [exact (proj1 Through)|exact (Steps _)].
    - intros [Bad|Bad]; discriminate. }
  split; [exact End|].
  pose proof (projected_view i sigma (fun _ => c) K own h M n (Normal (RVal VUnit)) At) as View.
  assert (Tidy : NativeUnrBufferHost.tidy (actual i) own h)
    by (destruct At as ([_ Seen] & _); inversion Seen; assumption).
  pose proof (linked_view _ _ _ _ _ _ _ _ _ Link Tidy View) as Map.
  destruct (level_frame _ _ _ _ _ _ _ _ Earlier Put Map Count) as [Kept Fresh].
  set (u := frame_at a N n (has_level r)).
  split; [exact (running_link _ _ _ _ _ _ _ _ _ _ _ _ (memory u) (next u) Link End Kept)|].
  split; [exact Fresh|]. split; [exact Table|]. split; [exact Low|].
  unfold u, frame_at. cbn [born memory next].
  rewrite NativeCxxLogic.fetch_there by (change (a <> S n); lia).
  destruct r as [|r]; [now rewrite (Put : N = M)|].
  now rewrite (variable_sibling a (NativeKernelLinearRanges.fuel_place a) _ _ _ _ eq_refl eq_refl Put).
Qed.

Lemma variable_client : forall i origin base history sigma own h p q rest K M n
    a pending D m slot_id root_id vt cq gq tree dt g A B method j r,
  let c := body_at_cell a p q rest in
  carrying i origin base history sigma own h c K M n a pending D m slot_id root_id vt
    cq gq tree dt g A B method j ->
  fetch M (fuel_place a) = Some (enc_fuel r) -> (Z.of_nat r < 4294967296)%Z ->
  exists N es saved cmd,
    let start := at_host i sigma own h c K in let F := short_stack n K in
    let u := frame_at a N n (has_level r) in
    took_level a M r N /\ requests es = [] /\ host_walk start es (at_host i sigma own saved cmd F) /\
    carrying i origin base (history ++ es) sigma own saved cmd F (memory u) (next u)
      a pending D m slot_id root_id vt cq gq tree dt g A B method j /\
    match r with
    | 0 => exists fail, cmd = report_limit fail
    | S _ => cmd = key_code a p q n rest
    end.
Proof. intros. eapply client_scope_at; eassumption. Qed.

Definition call_render ty factors k := Invoke 311 [RLoc ty;RLoc factors] k.
Definition render_call ty q := call_render ty (at_cell q).
Lemma begin_variable : forall a arg n rest, exists k,
  variable_key a arg n rest = call_render (type_ref arg) (factors_ref arg) k.
Proof.
  intros *. eexists. lazymatch goal with |- ?x = _ =>
    let c := eval hnf in x in change x with c end.
  unfold call_render. reflexivity.
Qed.
Lemma begin_key : forall a p q n rest, exists k,
  key_code a p q n rest = render_call (NativeCxxValue.member p F_type) q k.
Proof. intros. apply begin_variable. Qed.

Definition variable_frame a n w s x y M :=
  exists L r, a < n /\ (Z.of_nat (S r) < 4294967296)%Z /\
    NativeKernelLinear.level_at L a r /\
    M = memory (frame_at a (singleton_heap L n w s x y) (S (S n)) true).

Definition at_render i origin a pending D m slot_id root_id vt cq gq tree w s x y fuel initial :=
  exists plan history sigma own h k K M n p dt g A B method j rest ret fields r,
    let q := S n in let start := S (S n) in let f := S (S start) in
    let ty := NativeCxxValue.member p F_type in
    let c := render_call ty q ret in let F := short_stack start (singleton_stack n k K) in
    carrying i origin plan history sigma own h c F M f a pending D m slot_id root_id vt
      cq gq tree dt g A B method j /\
    kernel_function 443 = Some (variable_method rest) /\ key_code a p q start rest = c /\
    fetch M (at_cell a) = Some (VObj C_Builder fields) /\
    fetch M ty = Some (type_value w s) /\ root ty <> a /\
    lookup q M = Some (Cell 0 (singleton w s x y)) /\ own q = false /\
    copying (quotient_value w s x y) = CopyOk /\
    Nat.pred fuel = S r /\ fetch M (fuel_place a) = Some (enc_fuel r) /\
    (arranged a initial -> arranged a M) /\ variable_frame a n w s x y M.

Lemma render_argument : forall (prepared : bool) i origin plan history sigma own h p k K M n
    a pending D m slot_id root_id vt cq gq tree dt g A B method j
    w s x y fuel fields,
  let args := if prepared then prepared_args a p w s x y else recursive_args a p w s x y in
  let clock := if prepared then S n else n in
  carrying i origin plan history sigma own h (Invoke 443 args k) K M clock
    a pending D m slot_id root_id vt cq gq tree dt g A B method j -> a < n ->
  fetch M (at_cell a) = Some (VObj C_Builder fields) ->
  fetch M (NativeCxxValue.member p F_type) = Some (type_value w s) -> root p <> a ->
  copying (quotient_value w s x y) = CopyOk ->
  fetch M (fuel_place a) = Some (enc_fuel (Nat.pred fuel)) ->
  (Z.of_nat fuel < 4294967296)%Z ->
  client_exit i origin \/ at_render i origin a pending D m slot_id root_id vt cq gq tree w s x y fuel M.
Proof.
  intros * Before Earlier Builder Ty Away Copy Read Bound.
  pose proof (running_below _ _ _ _ _ _ _ _ (proj1 (proj2 Before))) as Low.
  assert (Here : root p < clock) by exact (NativeCxxLogic.fetch_root _ _ _ _ Ty Low).
  assert (Time : clock <= S n) by (unfold clock; destruct prepared; lia).
  destruct variable_method_site as [rest Site].
  destruct (singleton_client i origin plan history sigma own h p w s x y k K M n
    a pending D m slot_id root_id vt cq gq tree dt g A B method j rest prepared Before Ty Copy Site)
    as (es & saved & entry & _ & _ & End).
  destruct (if prepared then None else serve (actual i) n 0 (vector_payment w s x y)).
  { destruct End as (_ & Path & Seen). left. eapply client_thrown; [exact Path|exact Seen]. }
  destruct End as (_ & Ready & Clean & Seen).
  set (P := singleton_heap M n w s x y).
  assert (F : fetch P (fuel_place a) = Some (enc_fuel (Nat.pred fuel))).
  { unfold P, singleton_heap. rewrite NativeCxxLogic.fetch_there; [exact Read|change (a <> S n); lia]. }
  destruct (variable_client i origin plan (history ++ es) sigma own entry p (S n) rest
    (singleton_stack n k K) P (S (S n)) a pending D m slot_id root_id vt cq gq tree dt g A B method j
    (Nat.pred fuel) Ready F ltac:(lia)) as (N & fs & held & cmd & Put & _ & _ & Active & Case).
  destruct (Nat.pred fuel) as [|r] eqn:Level.
  { destruct Case as [fail ->]. destruct Active as (Run & At & _).
    left. right. do 8 eexists. exact (conj Run At). }
  subst cmd.
  destruct (begin_key a p (S n) (S (S n)) rest) as [ret Call].
  assert (Old : fetch P (at_cell a) = Some (VObj C_Builder fields)).
  { unfold P, singleton_heap. rewrite NativeCxxLogic.fetch_there; [exact Builder|change (a <> S n); lia]. }
  pose proof (level_read _ _ _ _ F Put) as Left.
  change (assign false P (NativeKernelLinearRanges.fuel_place a) (V_index r) = Some N) in Put.
  destruct (builder_write P N a fields (NativeKernelLinearRanges.fuel_place a) _ _
    F_fuel_ [PField F_remaining_] Old eq_refl eq_refl Put) as (fields' & New).
  right. exists plan,((history ++ es) ++ fs),sigma,own,held,k,K,
    (memory (frame_at a N (S (S n)) (has_level (S r)))),n,p,dt,g,A,B,method,j,rest,ret,fields',r.
  split; [now rewrite Call in Active|]. split; [exact Site|]. split; [exact Call|].
  unfold frame_at. cbn [born memory next].
  split.
  { rewrite NativeCxxLogic.fetch_there; [exact New|change (a <> S (S (S n))); lia]. }
  split.
  { rewrite NativeCxxLogic.fetch_there.
    - unfold fetch. change (root (NativeCxxValue.member p F_type)) with (root p).
      rewrite (NativeUnrBufferEvidence.assign_spares _ _ _ _ _ _ Put Away). exact Seen.
    - change (root p <> S (S (S n))). lia. }
  split; [exact Away|]. split.
  { rewrite NativeCxxHeapLogic.lookup_cons_ne by lia.
    rewrite (NativeUnrBufferEvidence.assign_spares _ _ _ _ _ _ Put)
      by (change (S n <> a); lia).
    unfold P, singleton_heap. cbn [lookup]. now rewrite Nat.eqb_refl. }
  split; [exact Clean|]. split; [exact Copy|]. split; [exact Level|].
  split.
  { rewrite NativeCxxLogic.fetch_there; [exact Left|change (a <> S (S (S n))); lia]. }
  split.
  - intros Layout. apply arranged_fresh; [lia|].
    apply (arranged_fuel _ _ _ _ Put). unfold P,singleton_heap.
    apply arranged_fresh; [lia|exact Layout].
  - destruct (NativeKernelLinearRanges.assign_below _ (S n) _ _ (NativeKernelLinearRanges.fuel_place a)
      _ _ ltac:(change (a <> S n); lia) Put) as (L & Updated & ->).
    exists L,r. split; [exact Earlier|]. split; [lia|]. split; [|reflexivity].
    exact (proj2 (NativeKernelLinearMembers.level_assigned _ _ _ _ Updated)).
Qed.

Lemma reach_render : forall i origin plan history sigma own h p k K M n
    a pending D m slot_id root_id vt cq gq tree dt g A B method j
    w s x y fuel fields,
  carrying i origin plan history sigma own h (Invoke 443 (recursive_args a p w s x y) k) K M n
    a pending D m slot_id root_id vt cq gq tree dt g A B method j ->
  fetch M (at_cell a) = Some (VObj C_Builder fields) ->
  fetch M (NativeCxxValue.member p F_type) = Some (type_value w s) -> root p <> a ->
  copying (quotient_value w s x y) = CopyOk ->
  fetch M (fuel_place a) = Some (enc_fuel (Nat.pred fuel)) ->
  (Z.of_nat fuel < 4294967296)%Z ->
  client_exit i origin \/ at_render i origin a pending D m slot_id root_id vt cq gq tree w s x y fuel M.
Proof.
  intros * Before Builder Ty Away Copy Read Bound.
  pose proof (running_below _ _ _ _ _ _ _ _ (proj1 (proj2 Before))) as Low.
  exact (render_argument false i origin plan history sigma own h p k K M n
    a pending D m slot_id root_id vt cq gq tree dt g A B method j w s x y fuel fields
    Before (NativeCxxLogic.fetch_root _ _ _ _ Builder Low) Builder Ty Away Copy Read Bound).
Qed.

Definition front_scope := Scope [""] "" "kernel/src/arithmetic.cpp" [].
Definition front_body body :=
  SBlock (SSeq
    (SDecl (TyName "Term" []) "product" (IEq (ECall (EMember (EId "factors" []) "front") [])))
    (SSeq (SFor (SDecl (TyName "std::size_t" []) "index" (IEq (EInt 1 SufNone)))
      (EBin BLt (EId "index" []) (ECall (EMember (EId "factors" []) "size") []))
      (EUn UPreInc (EId "index" [])) body)
     (SReturn (Some (EId "product" []))))).
Definition render_method body :=
  Func "render_factors" "kernel/src/arithmetic.cpp" false "" false false false []
    [Param (TyRef (TyConst (TyName "IntType" []))) "type";
     Param (TyRef (TyConst (TyName "std::vector" [TyName "Term" []]))) "factors"] [None;None]
    (TyName "Term" []) [] (Some (front_body body)).
Definition render_at marks ty q body :=
  NativeUnrSource.body_in kernel_names kernel_global kernel_layout kernel_tables
    marks front_scope (ByValue (RClass C_Term)) (front_body body)
    [("factors",LRef (RVec (RClass C_Term)) q); ("type",LRef (RClass C_IntType) ty)] Return.
Definition rendering marks ty q := render_at marks ty (at_cell q).

Lemma render_site : exists body, kernel_function 311 = Some (render_method body).
Proof.
  let f := eval vm_compute in (kernel_function 311) in
  change (exists body, f = Some (render_method body)). eexists. reflexivity.
Qed.

Lemma render_marks :
  NativeUnrMarks.declared_class NativeUnrRun.kernel_marks front_scope "factors" = None /\
  NativeUnrMarks.table_here NativeUnrRun.kernel_marks front_scope (EId "factors" []) = false.
Proof. vm_compute. split; reflexivity. Qed.

Definition starts_render_at q value c K s d F u :=
  exists k J t, paired c K s (Peek q k) J t /\
    fetch (memory t) q = Some value /\
    crosses_factors q (k value) J t d F u.
Definition starts_render q := starts_render_at (at_cell q).

Definition open_render_ref ty q body :=
  NativeUnrLibrary.bind_reference kernel_layout (RClass C_IntType) (RLoc ty) (fun typ =>
    NativeUnrLibrary.bind_reference kernel_layout (RVec (RClass C_Term)) (RLoc q) (fun factors =>
      NativeUnrSource.body_in kernel_names kernel_global kernel_layout kernel_tables
        NativeUnrRun.kernel_marks front_scope (ByValue (RClass C_Term)) (front_body body)
        [("factors",LRef (RVec (RClass C_Term)) factors); ("type",LRef (RClass C_IntType) typ)])) Return.
Definition open_render ty q := open_render_ref ty (at_cell q).

Lemma render_ref_entry : forall ty q body,
  kernel_function 311 = Some (render_method body) ->
  NativeUnrRun.kernel_enter 311 [RLoc ty;RLoc q] =
    open_render_ref ty q body.
Proof.
  intros * Site.
  pose proof (NativeUnrRunWithin.entered_function _ _ 0%N [RLoc ty;RLoc q] Site) as Entry.
  cbn [NativeUnrMarks.variant] in Entry. rewrite Entry. reflexivity.
Qed.

Lemma render_entry : forall ty q body,
  kernel_function 311 = Some (render_method body) ->
  NativeUnrRun.kernel_enter 311 [RLoc ty;RLoc (at_cell q)] =
    open_render ty q body.
Proof. intros. apply render_ref_entry. assumption. Qed.

Local Ltac factors_lookup plain vector :=
  head_command;
  lazymatch goal with |- context [NativeUnrSource.object_class ?marks front_scope ?env ?e] =>
    change (NativeUnrSource.object_class marks front_scope env e) with
      (NativeUnrMarks.declared_class marks front_scope "factors")
  end; rewrite plain, vector.

Definition single_factor u := VVec (RClass C_Term) [enc_of_term u].

(* On a singleton, copying the first term is the only allocation.
   The loop still consumes an order choice. Both orders remember
   the same heap, read size() and discharge the Unchanged check. *)
Lemma render_factor : forall marks ty q w s op x y M n k K body,
  let u := Syntax.Prim op w s [x;y] in
  NativeUnrMarks.declared_class marks front_scope "factors" = None ->
  NativeUnrMarks.table_here marks front_scope (EId "factors" []) = false ->
  NativeUnrMarks.given_here marks front_scope "product" = false ->
  root q < n -> fetch M q = Some (single_factor u) ->
  copying (enc_of_term u) = CopyOk ->
  exists c,
    crosses_factors q (render_at marks ty q body) (Caller k :: K) (State M n)
      (Acquire (copy_needs (enc_of_term u)) c) (Caller k :: K) (State M n) /\
    crosses_factors q c (Caller k :: K) (State M (S n))
      (k (RVal (enc_of_term u))) K (State M (S (S (S (S n))))).
Proof.
  intros * Plain Vector Local Below Look Copy.
  pose proof Look as Read. unfold fetch in Look.
  destruct (lookup (root q) M) as [cl|] eqn:Got; [|discriminate].
  destruct (current q cl) eqn:Now; [|discriminate].
  eexists. split.
  - do 4 eexists. split.
    { factors_lookup Plain Vector. head_command. apply paired_rest. }
    split; [exact Read|].
    head_command. eapply paired_part; [exact Got|exact Now|].
    head_command. eapply paired_load with (v := enc_of_term u).
    + eapply NativeCxxLogic.fetch_extend; [exact Got|exact Read|reflexivity].
    + reflexivity.
    + intros; discriminate.
    + head_command. rewrite Copy. head_command. apply paired_rest.
  - do 4 eexists. split.
    { head_command. apply paired_begin.
      head_command. apply paired_begin. head_command. control_step. head_command.
      apply paired_choice.
      { intro choice. cbv beta.
        assert (Order : choice mod 2 = 0 \/ choice mod 2 = 1)
          by (pose proof (Nat.mod_upper_bound choice 2 ltac:(discriminate)); lia).
        unfold in_any_order. cbn [map List.length NativeCxxOperands.indexed NativeCxxOperands.ordered].
        destruct Order as [-> | ->]; cbn [NativeCxxOperands.taken_out];
          rewrite Nat.mod_1_r; reflexivity. }
      head_command.
      refine (paired_step _ _ _ (Action Access) _ _ _ _ _ _ _ _ eq_refl _);
        [split; [reflexivity|intros; exact (conj I eq_refl)]|intros E pick; reflexivity|].
      head_command. factors_lookup Plain Vector. head_command. apply paired_rest. }
    split.
    { cbn [tick born memory next]. rewrite !NativeCxxLogic.fetch_there;
        [exact Read|change (root q <> S n); lia|change (root q <> S (S n)); lia]. }
    head_command.
    refine (paired_step _ _ _ (Action Access) _ _ _ _ _ _ _ _ eq_refl _).
    + split; [reflexivity|intros; exact (conj I eq_refl)].
    + intros E pick. cbn [step NativeUnrMachine.perform].
      rewrite (proj2 (NativeCxxOperands.heap_same_iff _ _) eq_refl). reflexivity.
    + head_command. eapply paired_load;
        [unfold fetch; cbn [tick born memory next root at_cell lookup]; rewrite Nat.eqb_refl; reflexivity
        |reflexivity|intros; discriminate|].
      head_command. control_step. head_command. cbn [tick born memory next]. apply paired_leave.
      head_command. rewrite Local. head_command. eapply paired_load;
        [unfold fetch; cbn [tick born memory next root at_cell lookup]; rewrite Nat.eqb_refl; reflexivity
        |reflexivity|intros; discriminate|].
      head_command. cbn [tick born memory next]. apply paired_leave.
      head_command. control_step. apply paired_rest.
Qed.

Lemma render_product : forall marks ty q w s x y M n k K g body,
  NativeUnrMarks.declared_class marks front_scope "factors" = None ->
  NativeUnrMarks.table_here marks front_scope (EId "factors" []) = false ->
  NativeUnrMarks.given_here marks front_scope "product" = false ->
  q < n -> lookup q M = Some (Cell g (singleton w s x y)) ->
  copying (quotient_value w s x y) = CopyOk ->
  exists c,
    crosses_factors (at_cell q) (rendering marks ty q body) (Caller k :: K) (State M n)
      (Acquire (quotient_copy w s x y) c) (Caller k :: K) (State M n) /\
    crosses_factors (at_cell q) c (Caller k :: K) (State M (S n))
      (k (RVal (quotient_value w s x y))) K (State M (S (S (S (S n))))).
Proof. intros * Plain Vector Local Low Look Copy.
  exact (render_factor marks ty (at_cell q) w s Syntax.OQuot x y M n k K body Plain Vector Local Low
    (NativeCxxHeapLogic.fetch_cell _ _ _ _ Look) Copy). Qed.

Lemma render_from : forall ty q w s op x y M n k K,
  let u := Syntax.Prim op w s [x;y] in
  fetch M ty = Some (type_value w s) ->
  root q < n -> fetch M q = Some (single_factor u) ->
  copying (enc_of_term u) = CopyOk ->
  exists c,
    starts_render_at q (single_factor u) (call_render ty q k) K (State M n)
      (Acquire (copy_needs (enc_of_term u)) c) (Caller k :: K) (State M n) /\
    crosses_factors q c (Caller k :: K) (State M (S n))
      (k (RVal (enc_of_term u))) K (State M (S (S (S (S n))))).
Proof.
  intros * Get Below Look Copy.
  destruct render_site as [body Site]. destruct render_marks as [Plain Vector].
  assert (Local : NativeUnrMarks.given_here NativeUnrRun.kernel_marks front_scope "product" = false)
    by (vm_compute; reflexivity).
  destruct (render_factor _ ty q w s op x y M n k K body Plain Vector Local Below Look Copy)
    as (c & Open & Close).
  exists c. split; [|exact Close].
  do 3 eexists. split.
  { unfold call_render. control_step. rewrite (render_ref_entry _ _ _ Site).
    head_command. eapply paired_peek; [exact Get|intros; discriminate|].
    head_command. apply paired_rest. }
  split; [exact Look|exact Open].
Qed.

Lemma render_one : forall ty q w s x y M n k K g,
  fetch M ty = Some (type_value w s) ->
  q < n -> lookup q M = Some (Cell g (singleton w s x y)) ->
  copying (quotient_value w s x y) = CopyOk ->
  exists c,
    starts_render q (singleton w s x y) (render_call ty q k) K (State M n)
      (Acquire (quotient_copy w s x y) c) (Caller k :: K) (State M n) /\
    crosses_factors (at_cell q) c (Caller k :: K) (State M (S n))
      (k (RVal (quotient_value w s x y))) K (State M (S (S (S (S n))))).
Proof. intros * Get Low Look Copy.
  exact (render_from ty (at_cell q) w s Syntax.OQuot x y M n k K Get Low
    (NativeCxxHeapLogic.fetch_cell _ _ _ _ Look) Copy). Qed.

Local Abbreviation shown i sigma own h c K u :=
  (client_at i (at_host i sigma own h c K) (sigma,Running c K u)).
Local Abbreviation whole := NativeUnrBufferHost.whole.
Local Abbreviation source i pi := (course drawing reply event count (stepping i) pi).

Lemma fresh_peek : forall i sigma own h p k K s v,
  let c := Peek p k in let before := at_host i sigma own h c K in
  let d := (sigma,Running c K s) in
  fetch (memory s) p = Some v -> whole own p = false ->
  shown i sigma own h c K s ->
  (forall r, stepping i r d = Some (Action Access,(sigma,Running (k v) K s))) /\
  shown i sigma own h (k v) K s /\
  non_table_step before = Some (Action Access,at_host i sigma own h (k v) K).
Proof.
  intros * Read Free ((_ & Seen) & (G & Lead & Accounts & Tags) & _).
  assert (Source : forall r, stepping i r d = Some (Action Access,(sigma,Running (k v) K s))).
  { intros r. unfold d,c,stepping,pace. cbn [step NativeUnrMachine.perform fst snd].
    rewrite Read. reflexivity. }
  split; [exact Source|].
  cbn [snd] in Seen. inversion Seen as [cmd L held entry T| | |]; subst.
  split.
  - split; [split; [reflexivity|constructor; exact T]|]. split; [|exact I].
    eexists. split; [exact (NativeUnrBufferJoin.LedNext _ _ _ (reply_at (actual i) 0) _ _ Lead (Source _))|].
    split; [apply NativeUnrBufferSteps.accounts_step; [exact Accounts|exact I]|exact Tags].
  - unfold before,c. cbn [non_table_step at_table calls_table snd fst].
    unfold NativeUnrBufferEndpoint.stepP,NativeUnrBufferEndpoint.advance,NativeUnrBufferHost.ppace.
    cbn [fst snd NativeUnrBufferHost.pstep NativeUnrBufferHost.pperform].
    rewrite Free. destruct (resolve NativeUnrBufferSource.kernel_anatomy own h p) as [l|] eqn:Spot.
    + rewrite (NativeUnrBufferClient.resolve_reads _ _ _ _ Spot
        (NativeUnrBufferHost.whole_false _ _ Free)) in Read.
      rewrite Read. reflexivity.
    + rewrite (NativeUnrBufferClient.resolve_none _ _ _ Spot) in Read. discriminate.
Qed.

Lemma start_render_at : forall q v c K s d F u, starts_render_at q v c K s d F u ->
  forall i sigma own h, whole own q = false -> shown i sigma own h c K s ->
  exists es h', requests es = [] /\ shown i sigma own h' d F u /\
    (forall pi, source i pi (sigma,Running c K s) es (sigma,Running d F u)) /\
    host_walk (at_host i sigma own h c K) es (at_host i sigma own h' d F).
Proof.
  intros * (k & J & t & First & Get & Cross) i sigma own h Clean At.
  rename Clean into Free.
  destruct (First i sigma own h At) as (es & saved & Cost & Walk & Path & Seen).
  destruct (fresh_peek _ _ _ _ _ _ _ _ _ Get Free Seen) as (Step & During & More).
  destruct (read_factors _ _ _ _ _ _ _ Cross _ _ _ _ During)
    as (fs & after & Price & End & Run & Physical & _).
  unfold physical in Physical. rewrite Free in Physical.
  exists (es ++ Action Access :: fs),after. split.
  { unfold requests in *. rewrite flat_map_app, Cost. exact Price. }
  split; [exact End|]. split.
  - intro pi. eapply course_app; [exact (Path _)|]. econstructor; [exact (Step _)|exact (Run _)].
  - eapply walks_together; [exact Walk|]. econstructor; eassumption.
Qed.

Lemma start_client : forall q v c K s d F u, starts_render q v c K s d F u ->
  forall i sigma own h, own q = false -> shown i sigma own h c K s ->
  exists es h', requests es = [] /\ shown i sigma own h' d F u /\
    (forall pi, source i pi (sigma,Running c K s) es (sigma,Running d F u)) /\
    host_walk (at_host i sigma own h c K) es (at_host i sigma own h' d F).
Proof. intros * Open i sigma own h Clean At.
  eapply start_render_at; [exact Open| |exact At].
  unfold whole. change (root (at_cell q)) with q. now rewrite Clean. Qed.

Definition find_stmt :=
  SIf false
    (SDecl (TyConst TyAuto) "found"
      (IEq (ECall (EMember (EId "variables_" []) "find") [EId "key" []])))
    (CExpr (EBin BNe (EId "found" []) (ECall (EMember (EId "variables_" []) "end") [])))
    (SBlock (SReturn (Some (EArrow (EId "found" []) "second")))) SSkip.
Lemma find_stmt_site : forall rest,
  kernel_function 443 = Some (variable_method rest) -> exists tail, rest = SSeq find_stmt tail.
Proof.
  intros * Site.
  assert (At : exists tail, kernel_function 443 = Some (variable_method (SSeq find_stmt tail))).
  { let decl := eval vm_compute in (kernel_function 443) in
    change (exists tail, decl = Some (variable_method (SSeq find_stmt tail))).
    eexists. reflexivity. }
  destruct At as [tail At]. rewrite At in Site. injection Site as <-. now exists tail.
Qed.

Definition find_call a key k := Invoke 135 [RLoc (vars a);RLoc (at_cell key)] k.

Lemma render_branch : forall i origin plan history sigma own h k K M n ty q w s op x y
    a pending D m slot_id root_id vt cq gq tree dt g A B method j,
  let u := Syntax.Prim op w s [x;y] in
  carrying i origin plan history sigma own h (call_render ty q k) K M n
    a pending D m slot_id root_id vt cq gq tree dt g A B method j ->
  fetch M ty = Some (type_value w s) -> fetch M q = Some (single_factor u) ->
  whole own q = false -> copying (enc_of_term u) = CopyOk ->
  (exists es events held err,
    let target := (sigma,Unwound err (Caller k :: K) (State M (S n))) in
    let final := response_point (actual i) sigma own held k (Caller k :: K) (Thrown err) 0 in
    requests es = [(n,0,copy_needs (enc_of_term u))] /\ requests events = requests es /\
    host_walk (at_host i sigma own h (call_render ty q k) K) events final /\
    through_call i origin (table_reply i plan) (history ++ es) target /\ client_at i final target) \/
  exists es events saved,
    requests es = [(n,0,copy_needs (enc_of_term u))] /\ requests events = requests es /\
    host_walk (at_host i sigma own h (call_render ty q k) K) events
      (at_host i sigma own saved (k (RVal (enc_of_term u))) K) /\
    carrying i origin plan (history ++ es) sigma own saved (k (RVal (enc_of_term u))) K M
      (S (S (S (S n)))) a pending D m slot_id root_id vt cq gq tree dt g A B method j.
Proof.
  intros * (Through & At & Link & Count & Table) Ty Look Clean Copy.
  pose proof (running_below _ _ _ _ _ _ _ _ At) as Below.
  destruct (render_from ty q w s op x y M n k K Ty (NativeCxxLogic.fetch_root _ _ _ _ Look Below) Look Copy) as (c & Open & Close).
  destruct (start_render_at _ _ _ _ _ _ _ _ Open i sigma own h Clean At)
    as (pre & enter & Cost & Ready & Steps & Walk).
  set (call := Acquire (copy_needs (enc_of_term u)) c).
  set (F := Caller k :: K).
  assert (Before : through_call i origin (table_reply i plan) (history ++ pre)
    (sigma,Running call F (State M n))).
  { apply keep_course; [eapply course_app; [exact (proj1 Through)|exact (Steps _)]|].
    intros [Bad|Bad]; discriminate. }
  set (grant :=
    match serve (actual i) n 0 (copy_needs (enc_of_term u)) with
    | Some err => Thrown err
    | None => Normal (RVal VUnit)
    end).
  assert (Charge : passage (actual i) [(n,0,copy_needs (enc_of_term u))] (Running call F (State M n))
    (ends (fun _ => c) F (State M (S n)) grant)).
  { unfold call,grant. apply pass_acquire. cbn [tick next memory].
    destruct (serve (actual i) n 0 (copy_needs (enc_of_term u))); apply resting. }
  destruct (client_progress i origin _ plan sigma own enter call F M n (fun _ => c) F
    (State M (S n)) grant _ Before Ready Charge) as (events & paid & last & Price & Toll & Paid & Run & Seen).
  destruct grant as [v|err].
  2: { left. exists (pre ++ events),(pre ++ paid),last,err.
       split; [unfold requests in *; now rewrite flat_map_app,Cost|].
       split; [unfold requests in *; now rewrite !flat_map_app,Price,Toll|].
       split; [exact (walks_together _ _ _ Walk _ _ Paid)|].
       rewrite app_assoc. exact (conj Run Seen). }
  destruct (read_factors _ _ _ _ _ _ _ Close i sigma own last Seen)
    as (rest & saved & Free & End & Path & Physical & _).
  rename Clean into NotOwned.
  unfold physical in Physical. rewrite NotOwned in Physical.
  right. exists (pre ++ events ++ rest),(pre ++ paid ++ rest),saved.
  split.
  { unfold requests in *. rewrite !flat_map_app, Cost, Free, app_nil_r. exact Price. }
  split.
  { unfold requests in *. rewrite !flat_map_app, Price, Toll. reflexivity. }
  split.
  { eapply walks_together; [exact Walk|]. eapply walks_together; [exact Paid|exact Physical]. }
  split.
  - apply keep_course; [|intros [Bad|Bad]; discriminate].
    rewrite !app_assoc. eapply course_app; [exact (proj1 Run)|exact (Path _)].
  - split; [exact End|]. split; [|exact (conj Count Table)].
    set (first := call_render ty q k).
    pose proof (projected_view i sigma (fun _ => first) K own h M n (Normal (RVal VUnit)) At) as View.
    assert (Tidy : NativeUnrBufferHost.tidy (actual i) own h)
      by (destruct At as ([_ Read] & _); inversion Read; assumption).
    pose proof (linked_view _ _ _ _ _ _ _ _ _ Link Tidy View) as Map.
    exact (running_link _ _ _ _ _ _ _ _ _ _ _ _ _ _ Link End
      (map_clock _ _ _ _ _ (S (S (S (S n)))) Map)).
Qed.

Lemma rendered_at : forall i origin plan history sigma own h k K M n ty q w s op x y
    a pending D m slot_id root_id vt cq gq tree dt g A B method j,
  let u := Syntax.Prim op w s [x;y] in
  carrying i origin plan history sigma own h (call_render ty q k) K M n
    a pending D m slot_id root_id vt cq gq tree dt g A B method j ->
  fetch M ty = Some (type_value w s) -> fetch M q = Some (single_factor u) ->
  whole own q = false -> copying (enc_of_term u) = CopyOk ->
  client_exit i origin \/
  exists es events saved,
    requests es = [(n,0,copy_needs (enc_of_term u))] /\ requests events = requests es /\
    host_walk (at_host i sigma own h (call_render ty q k) K) events
      (at_host i sigma own saved (k (RVal (enc_of_term u))) K) /\
    carrying i origin plan (history ++ es) sigma own saved (k (RVal (enc_of_term u))) K M
      (S (S (S (S n)))) a pending D m slot_id root_id vt cq gq tree dt g A B method j.
Proof.
  intros * Before Ty Look Clean Copy.
  destruct (render_branch i origin plan history sigma own h k K M n ty q w s op x y
    a pending D m slot_id root_id vt cq gq tree dt g A B method j Before Ty Look Clean Copy)
    as [(es & events & held & err & _ & _ & _ & Run & Seen)|Normal].
  - left. eapply client_thrown; [exact Run|exact Seen].
  - now right.
Qed.

Lemma rendered : forall i origin plan history sigma own h k K M n ty q g0 w s x y
    a pending D m slot_id root_id vt cq gq tree dt g A B method j,
  carrying i origin plan history sigma own h (render_call ty q k) K M n
    a pending D m slot_id root_id vt cq gq tree dt g A B method j ->
  fetch M ty = Some (type_value w s) -> lookup q M = Some (Cell g0 (singleton w s x y)) ->
  own q = false -> copying (quotient_value w s x y) = CopyOk ->
  client_exit i origin \/
  exists es events saved,
    requests es = [(n,0,quotient_copy w s x y)] /\ requests events = requests es /\
    host_walk (at_host i sigma own h (render_call ty q k) K) events
      (at_host i sigma own saved (k (RVal (quotient_value w s x y))) K) /\
    carrying i origin plan (history ++ es) sigma own saved (k (RVal (quotient_value w s x y))) K M
      (S (S (S (S n)))) a pending D m slot_id root_id vt cq gq tree dt g A B method j.
Proof. intros * Current Ty Look Free Copy.
  eapply rendered_at with (op := Syntax.OQuot); [exact Current|exact Ty|exact (NativeCxxHeapLogic.fetch_cell _ _ _ _ Look)| |exact Copy].
  unfold whole. change (root (at_cell q)) with q. now rewrite Free. Qed.

Definition resolver c := match c with Invoke _ _ k => k | _ => Return end.

(* Keep the continuation as well as the address of the typed key.
   A later proof can resume the exact marked find that was reached. *)
Definition at_key a ty w s u ret f k :=
  exists load enter,
    ret (RVal (enc_of_term u)) = Load ty load /\
    load (type_value w s) = Begin (enc_typed w s u) enter /\
    enter (at_cell f) = find_call a f k.
Definition key_resume a ty w s x y := at_key a ty w s (quotient w s x y).

Local Ltac next_equal :=
  lazymatch goal with |- ?x = _ => let c := eval hnf in x in change x with c end.

Lemma resolve_key : forall a arg n tail w s u f ret,
  variable_key a arg n (SSeq find_stmt tail) = call_render (type_ref arg) (factors_ref arg) ret ->
  exists k, at_key a (type_ref arg) w s u ret f k.
Proof.
  intros * Callback.
  replace ret with (resolver (variable_key a arg n (SSeq find_stmt tail))) by (rewrite Callback; reflexivity).
  clear Callback. unfold variable_key, run_statement.
  remember NativeUnrRun.kernel_marks as marks eqn:Marks.
  eexists. unfold at_key. do 2 eexists. split; [next_equal; reflexivity|].
  split; [next_equal; reflexivity|]. next_equal.
  assert (Mark : NativeUnrMarks.table_here marks division_scope (EId "variables_" []) = true)
    by (rewrite Marks; vm_compute; reflexivity).
  rewrite Mark. subst marks. rewrite NativeUnrTableDispatch.find_entry.
  next_equal. reflexivity.
Qed.

Lemma typed_key : forall a p q n tail w s x y f ret,
  key_code a p q n (SSeq find_stmt tail) = render_call (NativeCxxValue.member p F_type) q ret ->
  exists k, key_resume a (NativeCxxValue.member p F_type) w s x y ret f k.
Proof. intros * Call. exact (resolve_key a (temporary p q) n tail w s (quotient w s x y) f ret Call). Qed.

Lemma install_key : forall a ty w s u M f ret k K,
  at_key a ty w s u ret f k ->
  fetch M ty = Some (type_value w s) ->
  paired (ret (RVal (enc_of_term u))) K (State M f)
    (find_call a f k) (Automatic f :: K)
    (born (enc_typed w s u) (State M f)).
Proof.
  intros * (load & enter & Read & Start & Call) Ty.
  rewrite Read. eapply paired_load; [exact Ty|reflexivity|intros; discriminate|].
  rewrite Start. apply paired_begin. cbn [next]. rewrite Call. apply paired_rest.
Qed.

Lemma fill_typed_key : forall a ty w s x y M f ret k K,
  key_resume a ty w s x y ret f k ->
  fetch M ty = Some (type_value w s) ->
  paired (ret (RVal (quotient_value w s x y))) K (State M f)
    (find_call a f k) (Automatic f :: K)
    (born (enc_typed w s (quotient w s x y)) (State M f)).
Proof. intros * Resume Read. eapply install_key; eassumption. Qed.

Definition at_lookup i origin a pending D m slot_id root_id vt cq gq tree w s x y fuel initial :=
  exists plan history sigma own h k K M n p dt g A B method j tail ret fields r search,
    let q := S n in let start := S (S n) in let rendered_at := S (S start) in
    let f := S (S (S (S rendered_at))) in
    let ty := NativeCxxValue.member p F_type in let kv := enc_typed w s (quotient w s x y) in
    let F := Automatic f :: short_stack start (singleton_stack n k K) in
    let L := (f,Cell 0 kv) :: M in
    carrying i origin plan history sigma own h (find_call a f search) F L (S f)
      a pending D m slot_id root_id vt cq gq tree dt g A B method j /\
    kernel_function 443 = Some (variable_method (SSeq find_stmt tail)) /\
    key_code a p q start (SSeq find_stmt tail) = render_call ty q ret /\
    key_resume a ty w s x y ret f search /\
    fetch L (at_cell a) = Some (VObj C_Builder fields) /\
    fetch L ty = Some (type_value w s) /\ root ty <> a /\ root ty <> f /\
    lookup q L = Some (Cell 0 (singleton w s x y)) /\ own q = false /\
    copying (quotient_value w s x y) = CopyOk /\
    Nat.pred fuel = S r /\ fetch L (fuel_place a) = Some (enc_fuel r) /\
    (arranged a initial -> arranged a L) /\ variable_frame a n w s x y M.

Lemma reach_lookup : forall i origin a pending D m slot_id root_id vt cq gq tree w s x y fuel initial,
  at_render i origin a pending D m slot_id root_id vt cq gq tree w s x y fuel initial ->
  client_exit i origin \/ at_lookup i origin a pending D m slot_id root_id vt cq gq tree w s x y fuel initial.
Proof.
  intros * (plan & history & sigma & own & h & k & K & M & n & p & dt & g & A & B & method & j &
    rest & ret & fields & r & Open & Site & Call & Obj & TypeAt & Apart & Look & Clean & Copy & Level & Fuel & Layout & Frame).
  destruct (find_stmt_site _ Site) as (tail & ->).
  set (q := S n). set (start := S (S n)). set (b := S (S start)). set (f := S (S (S (S b)))).
  set (ty := NativeCxxValue.member p F_type). set (F := short_stack start (singleton_stack n k K)).
  destruct (rendered i origin plan history sigma own h ret F M b ty q 0 w s x y
    a pending D m slot_id root_id vt cq gq tree dt g A B method j Open TypeAt Look Clean Copy)
    as [Early|(es & events & saved & _ & _ & _ & Through & At & Link & Count & Table & Low & Vars)];
    [now left|].
  destruct (typed_key a p q start tail w s x y f ret Call) as [search Resume].
  destruct (fill_typed_key _ _ _ _ _ _ _ _ _ _ F Resume TypeAt i sigma own saved At)
    as (fs & final & _ & _ & Path & Seen).
  pose proof (running_below _ _ _ _ _ _ _ _ At) as Below.
  assert (Earlier : a < f) by exact (NativeCxxLogic.fetch_root _ _ _ _ Obj Below).
  assert (Previous : root ty < f) by exact (NativeCxxLogic.fetch_root _ _ _ _ TypeAt Below).
  assert (Fresh : q < f) by exact (Below _ _ Look).
  right. exists plan,((history ++ es) ++ fs),sigma,own,final,k,K,M,n,p,dt,g,A,B,method,j,tail,ret,fields,r,search.
  set (kv := enc_typed w s (quotient w s x y)).
  set (L := (f,Cell 0 kv) :: M).
  assert (Same : forall place, root place < f -> fetch L place = fetch M place).
  { intros * Less. unfold L. rewrite NativeCxxLogic.fetch_there; [reflexivity|lia]. }
  split.
  - split.
    { apply keep_course; [|intros [Bad|Bad]; discriminate].
      eapply course_app; [exact (proj1 Through)|exact (Path _)]. }
    split; [exact Seen|].
    pose proof (projected_view i sigma (fun _ => ret (RVal (quotient_value w s x y))) F own saved
      M f (Normal (RVal VUnit)) At) as View.
    assert (Tidy : NativeUnrBufferHost.tidy (actual i) own saved)
      by (destruct At as ([_ Read] & _); inversion Read; assumption).
    pose proof (linked_view _ _ _ _ _ _ _ _ _ Link Tidy View) as Map.
    split.
    + eapply running_link with (c := find_call a f search) (K := Automatic f :: F)
        (M := L) (n := S f); [exact Link|exact Seen|].
      unfold L. eapply fresh_map; [exact (Nat.lt_neq _ _ Earlier)|exact Map].
    + split; [apply registered_fresh; [exact Earlier|exact Count]|].
      split; [exact Table|]. split; [exact Low|].
      exact (eq_trans (Same (vars a) Earlier) Vars).
  - split; [exact Site|]. split; [exact Call|]. split; [exact Resume|].
    split; [exact (eq_trans (Same (at_cell a) Earlier) Obj)|].
    split; [exact (eq_trans (Same ty Previous) TypeAt)|]. split; [exact Apart|].
    split; [exact (Nat.lt_neq _ _ Previous)|]. split.
    + change (lookup q L = Some (Cell 0 (singleton w s x y))). unfold L.
      rewrite NativeCxxHeapLogic.lookup_cons_ne; [exact Look|lia].
    + split; [exact Clean|]. split; [exact Copy|]. split; [exact Level|].
      split; [exact (eq_trans (Same (fuel_place a) Earlier) Fuel)|].
      split; [|exact Frame]. intros Old. unfold L. apply arranged_fresh; [lia|exact (Layout Old)].
Qed.

(* The empty return releases the quotient, runs the Scope destructor
   and reaches the caller with both tables still linked. *)
Local Abbreviation frame_heap a M n := (memory (frame_at a M n true)).

Lemma pop_builder : forall a t g M n pending D m slot gen vt j cl,
  a <> j ->
  map_at T_divisions (rows t) g (State ((j,cl)::M) n) (divisions_field a) ->
  registered a t ((j,cl)::M) pending -> variable_link a ((j,cl)::M) D m slot gen vt ->
  map_at T_divisions (rows t) g (State M n) (divisions_field a) /\
  registered a t M pending /\ variable_link a M D m slot gen vt.
Proof.
  intros * Apart (v & Look & Rest) (xs & Read & Size) (Table & Low & Vars).
  cbn [memory] in Look. rewrite NativeCxxHeapLogic.lookup_cons_ne in Look by exact Apart.
  rewrite NativeCxxLogic.fetch_there in Read,Vars by exact Apart.
  split; [exists v; exact (conj Look Rest)|]. split; [exists xs; exact (conj Read Size)|].
  exact (conj Table (conj Low Vars)).
Qed.

Definition guard_finish i origin plan history sigma own h k K M f p n rest a pending
    D m slot gen vt cq gq t dt g A B method j :=
  let q := quotient_cell (S (S n)) in
  let F := Automatic q :: division_stack n k K in
  let cmd := satisfied_guard a p n rest in
  let result := k (accepted VUnit) in
  exists L value fuel N es events final,
    M = (q,Cell 0 value) :: frame_heap a L n /\
    assign false L (NativeKernelLinearRanges.fuel_place a) (V_index fuel) = Some N /\
    NativeKernelLinear.level_at N a fuel /\
    requests es = [] /\ requests events = [] /\
    host_walk (at_host i sigma own h cmd F) events (at_host i sigma own final result K) /\
    carrying i origin plan (history ++ es) sigma own final result K N f
      a pending D m slot gen vt cq gq t dt g A B method j.

Lemma restore_builder : forall a t g L f n pending D m slot gen vt fuel N,
  a < n ->
  assign false L (NativeKernelLinearRanges.fuel_place a) (V_index fuel) = Some N ->
  map_at T_divisions (rows t) g (State L f) (divisions_field a) ->
  registered a t L pending -> variable_link a L D m slot gen vt ->
  map_at T_divisions (rows t) g (State N f) (divisions_field a) /\
  registered a t N pending /\ variable_link a N D m slot gen vt.
Proof.
  intros * Low Put View2 Count2 (Table & Below & Vars).
  assert (Away : a <> S n) by lia.
  assert (Variables : variable_link a N D m slot gen vt).
  { split; [exact Table|]. split; [exact Below|].
    now rewrite (variable_sibling a (NativeKernelLinearRanges.fuel_place a) _ _ _ _ eq_refl eq_refl Put). }
  (* level_frame uses the assignment alone. Its input parameter
     selects the stored numeral. Peel the frame from its result. *)
  assert (Update : took_level a L (S fuel) N) by exact Put.
  destruct (level_frame L N a (S fuel) t g n pending Low Update (map_clock _ _ _ _ _ n View2) Count2)
    as (Applied & Registered).
  assert (New : variable_link a (frame_heap a N n) D m slot gen vt).
  { destruct Variables as (Tbl & Small' & Current). split; [exact Tbl|]. split; [exact Small'|].
    unfold frame_at. cbn [born memory next]. rewrite NativeCxxLogic.fetch_there; assumption. }
  destruct (pop_builder a t g N f pending D m slot gen vt (S n) _ Away
    (map_clock _ _ _ _ _ f Applied) Registered New) as (Loaded & Now & _).
  exact (conj Loaded (conj Now Variables)).
Qed.

Lemma return_from_hit : forall i origin plan history sigma own h k K L f p n rest
    a pending D m slot gen vt cq gq t dt g A B method j value fuel,
  let q := quotient_cell (S (S n)) in
  let F := Automatic q :: division_stack n k K in
  let cmd := satisfied_guard a p n rest in
  let M := (q,Cell 0 value) :: frame_heap a L n in
  a < n -> (Z.of_nat fuel < 4294967296)%Z -> 0 < fuel ->
  fetch M (fuel_place a) = Some (enc_fuel (Nat.pred fuel)) ->
  carrying i origin plan history sigma own h cmd F M f
    a pending D m slot gen vt cq gq t dt g A B method j ->
  guard_finish i origin plan history sigma own h k K M f p n rest a pending
    D m slot gen vt cq gq t dt g A B method j.
Proof.
  intros * Low Small Positive Read (Run & At & Link & Count & Live).
  destruct fuel as [|r]; [lia|].
  assert (Fresh : a <> q) by (unfold q,quotient_cell,arg_cell; lia).
  assert (Away : a <> S n) by lia.
  unfold M,frame_at in Read. cbn [born memory next] in Read.
  rewrite NativeCxxLogic.fetch_there in Read by exact Fresh.
  rewrite NativeCxxLogic.fetch_there in Read by exact Away.
  pose proof (NativeCxxLogic.fetch_member _ _ F_remaining_ _ (V_index r) Read eq_refl) as Level.
  change (NativeKernelLinear.level_at L a r) in Level.
  destruct (level_raise _ _ _ Level) as [N Put].
  pose proof (passed_guard (actual i) a L n N r f p rest k K value Low Level Put) as Text.
  rewrite (fuel_restored _ Small) in Put.
  destruct (client_progress i origin history plan sigma own h cmd F M f
    k K (State N f) (Normal (accepted VUnit)) [] Run At Text)
    as (es & events & final & Free & Quiet & Walk & Path & Seen).
  exists L,value,(S r),N,es,events,final. split; [reflexivity|]. split; [exact Put|].
  split; [exact (proj2 (NativeKernelLinearMembers.level_assigned _ _ _ _ Put))|].
  split; [exact Free|]. split; [exact Quiet|]. split; [exact Walk|].
  split; [exact Path|]. split; [exact Seen|].
  pose proof (projected_view i sigma (fun _ => cmd) F own h M f (Normal (RVal VUnit)) At) as View.
  assert (Tidy : NativeUnrBufferHost.tidy (actual i) own h)
    by (destruct At as ([_ Reader] & _); inversion Reader; assumption).
  pose proof (linked_view _ _ _ _ _ _ _ _ _ Link Tidy View) as Map.
  destruct (pop_builder a t g _ f pending D m slot gen vt q _ Fresh Map Count Live)
    as (View1 & Count1 & Live1).
  unfold frame_at in View1,Count1,Live1. cbn [born memory next] in View1,Count1,Live1.
  destruct (pop_builder a t g L f pending D m slot gen vt (S n) _ Away View1 Count1 Live1)
    as (View2 & Count2 & Live2).
  destruct (restore_builder _ _ _ _ _ _ _ _ _ _ _ _ _ _ Low Put View2 Count2 Live2)
    as (Loaded & Now & Variables).
  split; [|exact (conj Now Variables)].
  exact (running_link _ _ _ _ _ _ _ _ _ _ _ _ _ _ Link Seen Loaded).
Qed.

Definition division_hit i origin a pending D m slot gen vt cq gq tree :=
  exists plan history sigma own h k K M f p n dt g A B method j rest,
    let q := at_cell (quotient_cell (S (S n))) in
    let stack := Automatic (root q) :: division_stack n k K in
    let code := guard_branch (SBlock (SReturnList [])) SSkip (SSeq variable_declaration rest) in
    let cmd := tail_at a p (at_cell (S n)) (RClass 9%positive) code (exit_scope n) q true in
    carrying i origin plan history sigma own h cmd stack M f a pending D m slot gen vt
      cq gq tree dt g A B method j /\
    guard_finish i origin plan history sigma own h k K M f p n rest a pending
      D m slot gen vt cq gq tree dt g A B method j.

(* The same continuation is reached from an outer registration
   and from each nested registration. Only the fuel and layout
   of this invocation need to survive the two source calls. *)
Lemma level_recurse : forall i origin a pending D m slot gen vt cq gq tree w s x y fuel M,
  fetch M (fuel_place a) = Some (enc_fuel fuel) ->
  (Z.of_nat fuel < 4294967296)%Z ->
  division_reached i origin a pending D m slot gen vt cq gq tree w s x y
    (fun N => debit a M fuel N /\ arranged a N) ->
  client_exit i origin \/ division_hit i origin a pending D m slot gen vt cq gq tree \/
  exists t' pos,
    rows t' = insert_at pos (division_row (quotient_key w s x y)) (rows tree) /\
    exists first, arranged a first /\
      at_lookup i origin a pending D m slot gen vt cq gq t' w s x y fuel first.
Proof.
  intros * Fuel Small [Early|Done]; [now left|].
  destruct Done as (plan & history & rho & owners & prior & k & J & N & b & p & r & t' & dt' & g & A &
    B & method & j & cmd & tail & fields & Run & At & Link & Count & Live & Obj & _ & Ty &
    Other & [Debit Layout] & _ & [ (-> & -> & L & Low & Heap) | (pos & rc & paid & Rows & -> & _ & _ & -> & Older) ]).
  - right. left. exists plan,history,rho,owners,prior,k,J,N,b,p,r,dt',g,A,B,method,j,tail.
    subst N. pose proof (conj Run (conj At (conj Link (conj Count Live)))) as Active.
    split; [exact Active|].
    exact (return_from_hit i origin plan history rho owners prior k J L b p r tail
      a pending D m slot gen vt cq gq tree dt' g A B method j (quotient_value w s x y)
      fuel Low Small (proj2 (Debit Fuel)) (proj1 (Debit Fuel)) Active).
  - pose proof (inserted_copy _ _ _ _ _ _ _ _ _ _ _ _ Link Rows) as Copy.
    set (F := Automatic (quotient_cell (S (S r))) :: division_stack r k J).
    destruct (render_argument true i origin plan history rho owners prior p rc F N (S (S paid))
      a pending D m slot gen vt cq gq t' dt' g A B method j w s x y fuel fields
      (conj Run (conj At (conj Link (conj Count Live)))) ltac:(lia) Obj Ty Other Copy (proj1 (Debit Fuel)) Small)
      as [Early|Ready]; [now left|].
    destruct (reach_lookup _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ready) as [Early|Next]; [now left|].
    right. right. exists t',pos. split; [exact Rows|]. exists N. exact (conj Layout Next).
Qed.

Theorem registration_recurse : forall i origin pre base sigma own h M n K a idx addr frame t ty factors
    kind cur conversion result yes no rest cont ret ix w s op x y fuel
    cq A B method j gq tree dt pending C D m action part slot gen vt resume stack xs ds L G St,
  let u := Syntax.Prim op w s [x;y] in
  NativeKernelLinear.builder_at M a ds L G fuel St ->
  variable_link a M D m slot gen vt ->
  fetch M (at_cell addr) = Some (enc_typed w s u) ->
  fetch M (at_cell idx) = Some (V_index ix) -> fits_index ix ->
  registration_response i origin pre base sigma own h M n K a idx addr frame t ty factors
    kind cur conversion result yes no rest cont ret ix w s op x y fuel
    cq A B method j gq tree dt pending C D m action part slot gen vt resume stack xs ->
  client_exit i origin \/
  exists D' m' vt',
    key_present (enc_typed w s u) vt' /\
    ((D' = D /\ m' = m /\ vt' = vt) \/
     exists at_ix, m' = S m /\ cells vt' = insert_at at_ix m (cells vt) /\
       rows vt' = insert_at at_ix (enc_typed w s u,V_index ix) (rows vt)) /\
    (division_hit i origin a pending D' m' slot gen vt' cq gq tree \/
     exists t' pos,
       rows t' = insert_at pos (division_row (quotient_key w s x y)) (rows tree) /\
       exists first, arranged a first /\
         at_lookup i origin a pending D' m' slot gen vt' cq gq t' w s x y fuel first).
Proof.
  intros * Builder Table Key Index Fit Response.
  destruct (NativeKernelLinearRanges.builder_fuel _ _ _ _ _ _ _ Builder) as (Fuel & _ & Bound).
  destruct (registration_level i origin pre base sigma own h M n K a idx addr frame t ty factors
    kind cur conversion result yes no rest cont ret ix w s op x y fuel
    cq A B method j gq tree dt pending C D m action part slot gen vt resume stack xs
    Table Key Index Fit Response) as [Early|(D' & m' & vt' & Size & Change & Done)]; [now left|].
  assert (Small : (Z.of_nat fuel < 4294967296)%Z).
  { change (fuel <= 4096) in Bound. lia. }
  destruct (level_recurse _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fuel Small Done)
    as [Early|Next]; [now left|].
  right. exists D',m',vt'. exact (conj Size (conj Change Next)).
Qed.
