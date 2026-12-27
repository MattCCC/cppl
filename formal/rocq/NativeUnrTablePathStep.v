(* Follow the selected divisions_.try_emplace through the first
   recursive variable call in Builder::define_division. *)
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
From CppL Require Syntax NativeCxxLogic NativeCxxHeapLogic NativeKernelLinear NativeKernelTrees
  NativeUnrBufferEndpoint NativeUnrBufferHost NativeUnrBufferEvidence NativeKernelLinearRanges
  NativeCxxOrderBridge NativeCxxOperands NativeKernelLinearMembers NativeKernelProjectionApart.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation host_walk := (walk NativeUnrBufferEndpoint.point event NativeUnrBufferEndpoint.stepP).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Abbreviation row_need T := ([Row (i_key T) (i_value T)]).

Definition variable_declaration :=
  SDecl TyAuto "quotient" (IEq (ECall (EMethod EThis true C_Builder 443)
    [EId "type" []; EList [EId "quotient_term" []]])).

Lemma recursive_site : forall yes no rest,
  kernel_function 449 = Some (division_method (guard_stmt yes no rest)) ->
  yes = SBlock (SReturnList []) /\ no = SSkip /\
  exists tail, rest = SSeq variable_declaration tail.
Proof.
  intros * Site.
  assert (At : exists tail, kernel_function 449 = Some (division_method
    (guard_stmt (SBlock (SReturnList [])) SSkip (SSeq variable_declaration tail)))).
  { let decl := eval vm_compute in
     (match kernel_function 449 with
      | Some f => match fn_body f with
        | Some (SBlock (SSeq _ (SSeq _ (SSeq _ (SSeq _ (SSeq _ (SSeq _ tail))))))) => tail
        | _ => SSkip end
      | _ => SSkip end) in exists decl; vm_compute; reflexivity. }
  destruct At as [tail Decl]. rewrite Decl in Site.
  injection Site as <- <- <-. split; [reflexivity|]. split; [reflexivity|]. now exists tail.
Qed.

Definition recursive_code a p frame ty q rest ret :=
  tail_at a p frame ty (guard_branch (SBlock (SReturnList [])) SSkip
      (SSeq variable_declaration rest)) ret q false.

Definition recursive_args a p w s x y :=
  [RLoc (at_cell a); RLoc (NativeCxxValue.member p F_type); RVal (VInit [quotient_value w s x y])].
Definition recursive_exit E n w s x y : ending rv :=
  match serve E (S n) 0 (quotient_copy w s x y) with
  | Some err => Thrown err
  | None => Normal (RVal VUnit)
  end.

(* Either argument can be evaluated first. Only the list argument
   reads the quotient and pays to copy it. *)
Lemma recurse_text : forall E a p frame ty q rest ret M n K w s x y fields,
  fetch M q = Some (quotient_value w s x y) ->
  fetch M (at_cell a) = Some (VObj C_Builder fields) ->
  copying (quotient_value w s x y) = CopyOk ->
  exists k,
    let invoke := Invoke 443 (recursive_args a p w s x y) k in
    passage E [(S n,0,quotient_copy w s x y)]
      (Running (recursive_code a p frame ty q rest ret) K (State M n))
      (ends (fun _ => invoke) K (State M (S (S n))) (recursive_exit E n w s x y)).
Proof.
  intros * Get Builder Fit.
  eexists. cbv zeta.
  lazymatch goal with |- passage _ _ (Running ?cmd _ _) _ =>
    let c := eval hnf in cmd in change cmd with c end.
  eapply pass_order. intro pick.
  lazymatch goal with |- context [in_any_order _ ?us _ _] =>
    let head := eval hnf in us in
    let args := lazymatch head with ?first :: ?tail =>
         let rest := eval hnf in tail in
         lazymatch rest with ?second :: _ => constr:([first;second]) end end in
    change us with args
  end.
  assert (Order : pick mod 2 = 0 \/ pick mod 2 = 1)
    by (pose proof (Nat.mod_upper_bound pick 2 ltac:(discriminate)); lia).
  unfold in_any_order. cbn [map List.length NativeCxxOperands.indexed NativeCxxOperands.ordered].
  destruct Order as [-> | ->]; cbn [NativeCxxOperands.taken_out].
  all: lazymatch goal with |- passage _ _ (Running ?cmd _ _) _ =>
    let c := eval hnf in cmd in change cmd with c end.
  all: eapply pass_load; [exact Get|reflexivity|reflexivity|].
  all: cbv beta; unfold copy at 1; rewrite Fit.
  all: eapply pass_acquire; unfold recursive_exit; cbn [tick next memory];
    destruct (serve E (S n) 0 (quotient_copy w s x y)); [apply resting|].
  all: eapply pass_peek; [exact Builder|reflexivity|apply resting].
Qed.

Lemma client_progress : forall i origin pre base sigma own h c K M n k F u r cost,
  let start := (sigma,Running c K (State M n)) in
  let next := ends k F u r in
  through_call i origin (table_reply i base) pre start ->
  client_at i (at_host i sigma own h c K) start ->
  passage (actual i) cost (snd start) next ->
  exists es events final,
    requests es = cost /\ requests events = cost /\
    host_walk (at_host i sigma own h c K) events (response_point (actual i) sigma own final k F r 0) /\
    through_call i origin (table_reply i base) (pre ++ es) (sigma,next) /\
    client_at i (response_point (actual i) sigma own final k F r 0) (sigma,next).
Proof.
  intros * Before At Text.
  pose proof (projected_view i sigma (fun _ => c) K own h M n (Normal (RVal VUnit)) At) as View.
  destruct At as ((_ & Seen) & (G & Lead & Accounts & Tags) & _).
  assert (Tidy : NativeUnrBufferHost.tidy (actual i) own h) by (inversion Seen; assumption).
  assert (Earlier : forall a, own a = true -> a < n).
  { change (forall a, own a = true -> a < NativeCxxValue.next (State M n)).
    rewrite <- View. exact (proj2 Tidy). }
  assert (Alive : live_client next) by (unfold next; destruct r; exact I).
  destruct (Text base) as (es & Steps & Price).
  destruct (trace_grants i base _ _ _ Steps Alive own G sigma Lead Accounts Tags Earlier)
    as (J & Reached & Charged).
  destruct (Text (turn (actual i))) as (events & Run & Paid).
  replace (NativeCxxOrderBridge.turning (actual i) (turn (actual i))) with (actual i) in Run
    by (generalize (actual i); intros []; reflexivity).
  destruct (replayed _ _ _ _ Run Alive sigma own h Seen Tags)
    as (final & Walk & _ & Visible & Marked).
  exists es,events,final. split; [exact Price|]. split; [exact Paid|]. split.
  - unfold next in Walk. destruct r; exact Walk.
  - split.
    + apply keep_course.
      * eapply course_app; [exact (proj1 Before)|exact (trace_course _ _ _ _ _ Steps sigma)].
      * unfold next. destruct r; intros [Bad|Bad]; discriminate.
    + unfold next in *. destruct r; refine (conj (conj eq_refl Visible) (conj _ I));
        exists J; exact (conj Reached (conj Charged Marked)).
Qed.

Lemma recursive_client : forall i origin pre base sigma own h c K M n k w s x y,
  let start := (sigma,Running c K (State M n)) in
  let r := recursive_exit (actual i) n w s x y in
  let next := ends k K (State M (S (S n))) r in
  let cost := [(S n,0,quotient_copy w s x y)] in
  through_call i origin (table_reply i base) pre start ->
  client_at i (at_host i sigma own h c K) start ->
  passage (actual i) cost (snd start) next ->
  exists es events final,
    requests es = cost /\ requests events = cost /\
    host_walk (at_host i sigma own h c K) events (response_point (actual i) sigma own final k K r 0) /\
    through_call i origin (table_reply i base) (pre ++ es) (sigma,next) /\
    client_at i (response_point (actual i) sigma own final k K r 0) (sigma,next).
Proof.
  intros * Before At Text. exact (client_progress i origin pre base sigma own h c K M n k
    K (State M (S (S n))) r cost Before At Text).
Qed.

Lemma builder_write : forall M N a fields p replace v field tail,
  fetch M (at_cell a) = Some (VObj C_Builder fields) ->
  root p = a -> NativeCxxValue.path p = PField field :: tail ->
  assign replace M p v = Some N ->
  exists fs, fetch N (at_cell a) = Some (VObj C_Builder fs).
Proof.
  intros * Get Root Field Put. unfold assign in Put. unfold fetch in *.
  change (root (at_cell a)) with a in *. rewrite Root, Field in Put.
  destruct (lookup a M) as [[g base]|] eqn:Here; [|discriminate Get].
  injection Get as ->. destruct (current p _); [|discriminate].
  cbn [contents path_set] in Put.
  destruct (step_get _ _) as [old|]; [|discriminate].
  destruct (path_set _ _ _) as [new|]; [|discriminate].
  cbn [step_set] in Put. destruct (field_set _ _ _) as [fs|]; [|discriminate].
  injection Put as <-. rewrite (NativeCxxHeapLogic.lookup_update_same _ _ _ _ Here).
  now exists fs.
Qed.

Lemma successful_row : forall E t row p M g res d ns t' N g' b f v,
  division_change E t row p M g res d ns t' N g' b f (Normal v) ->
  exists index fresh,
    v = put_answer (stamped g' p) index fresh /\
    if fresh then
      rows t' = insert_at index row (rows t) /\
      assign true M p (map_value T_divisions (rows t')) = Some N
    else t' = t /\ N = M.
Proof.
  intros E t row p M g [[i [|]]|e] d ns t' N g' b f v Change.
  - destruct Change as (_ & _ & _ & Same & -> & -> & ->).
    injection Same as ->. exists i,false. repeat split.
  - destruct Change as (_ & _ & End).
    destruct (serve E d 0 (row_need T_divisions)).
    + destruct End as (_ & Bad & _). discriminate.
    + destruct End as (_ & Same & -> & _ & Rows & Put).
      injection Same as ->. exists i,true. exact (conj eq_refl (conj Rows Put)).
  - destruct Change as (_ & _ & _ & Bad & _). discriminate.
Qed.

(* On a fresh insertion the actual row in the linked table justifies
   the copy. No new caller precondition on the quotient is needed. *)
Lemma inserted_copy : forall area h gq t dt g j w s x y before,
  linked area h gq t dt g ->
  rows t = insert_at j (division_row (quotient_key w s x y)) before ->
  copying (quotient_value w s x y) = CopyOk.
Proof.
  intros * (_ & _ & Keys & Fit & _) Rows.
  assert (Member : In (division_row (quotient_key w s x y)) (rows t)).
  { rewrite Rows. unfold insert_at. apply in_or_app. right. now left. }
  rewrite Keys in Member. apply in_map_iff in Member.
  destruct Member as ([[u sign] term] & Same & Here).
  apply every_forall in Fit.
  pose proof (proj2 (proj1 (Forall_forall _ _) Fit _ Here)) as Term.
  assert (Value : enc_of_term term = quotient_value w s x y).
  { injection Same as _ _ Body. unfold enc_of_term, enc_term. now rewrite Body. }
  rewrite <- Value. exact (NativeKernelTrees.tree_copies _ Term).
Qed.

(* The live Builder may have changed variable and division maps.
   Only the nested assignment to fuel_.remaining_ consumes a level. *)
Local Abbreviation fuel_place a := (NativeCxxValue.member (at_cell a) F_fuel_).

Lemma level_read : forall a M r N,
  fetch M (fuel_place a) = Some (enc_fuel r) ->
  took_level a M r N ->
  fetch N (fuel_place a) = Some (enc_fuel (Nat.pred r)).
Proof.
  intros a M [|r] N Read Put; [now rewrite (Put : N = M)|].
  cbn [took_level] in Put. unfold assign in Put. unfold fetch in Read |- *.
  change (root (NativeKernelLinearRanges.fuel_place a)) with a in Put.
  change (root (fuel_place a)) with a in Read |- *.
  destruct (lookup a M) as [[tag base]|] eqn:Here; [|discriminate].
  change (path_get [PField F_fuel_] base = Some (enc_fuel (S r))) in Read.
  change (NativeCxxValue.path (NativeKernelLinearRanges.fuel_place a)) with
    [PField F_fuel_;PField F_remaining_] in Put.
  cbn [contents path_set] in Put. cbn [path_get] in Read.
  destruct (step_get (PField F_fuel_) base) as [fuel|] eqn:Step; [|discriminate].
  injection Read as ->. destruct base; try discriminate.
  cbn [current NativeKernelLinearRanges.fuel_place member at_cell version enc_fuel
    step_get field_get step_set field_set Pos.eqb option_map] in Put.
  lazymatch type of Put with context [field_set ?f ?value ?fs] =>
    destruct (field_set f value fs) as [new|] eqn:Write; [|discriminate] end.
  injection Put as <-. rewrite (NativeCxxHeapLogic.lookup_update_same _ _ _ _ Here).
  cbn [current member at_cell version NativeCxxValue.path contents path_get app step_get].
  now rewrite (NativeKernelLinearMembers.field_get_set _ _ _ _ Write).
Qed.

Lemma fuel_sibling : forall a q M b v N,
  root q = a -> NativeKernelProjectionApart.divergent (NativeCxxValue.path q)
    (NativeCxxValue.path (fuel_place a)) = true ->
  assign b M q v = Some N -> fetch N (fuel_place a) = fetch M (fuel_place a).
Proof.
  intros * Root Apart Put. unfold assign in Put. unfold fetch.
  change (root (fuel_place a)) with a. rewrite <- Root.
  destruct (lookup _ M) as [cl|] eqn:Here; [|discriminate].
  destruct (current _ cl); [|discriminate].
  destruct (path_set _ _ _) as [w|] eqn:At; [|discriminate].
  injection Put as <-. rewrite (NativeCxxHeapLogic.lookup_update_same _ _ _ _ Here).
  exact (NativeKernelProjectionApart.path_write_frame _ _ _ _ At _ Apart).
Qed.

Definition debit a M r N :=
  fetch M (fuel_place a) = Some (enc_fuel r) ->
  fetch N (fuel_place a) = Some (enc_fuel (Nat.pred r)).

(* A fresh division goes back into Builder::variable with its actual
   typed quotient. A hit takes the empty return. Both paths retain
   the two physical tables, together with the live caller stack.
   The strengthened route records the fuel debit from the selected
   input heap. The earlier projections can still forget that fact. *)
Definition division_reached i origin a pending D m slot_id root_id vt cq gq tree w s x y
    (balance : list (nat * cell) -> Prop) :=
  exit_early i origin \/
  exists plan history sigma own h k K M f p n t' dt' g A B method j cmd rest fields,
    let q := at_cell (quotient_cell (S (S n))) in
    let stack := Automatic (root q) :: division_stack n k K in
    let target := (sigma,Running cmd stack (State M f)) in
    let code := guard_branch (SBlock (SReturnList [])) SSkip (SSeq variable_declaration rest) in
    through_call i origin (table_reply i plan) history target /\
    client_at i (at_host i sigma own h cmd stack) target /\
    linked (Site (divisions_field a) cq A B method j) h gq t' dt' g /\
    registered a t' M pending /\ variable_link a M D m slot_id root_id vt /\
    fetch M (at_cell a) = Some (VObj C_Builder fields) /\
    fetch M q = Some (quotient_value w s x y) /\
    fetch M (NativeCxxValue.member p F_type) = Some (type_value w s) /\
    root p <> a /\ balance M /\
    kernel_function 449 = Some (division_method
      (guard_stmt (SBlock (SReturnList [])) SSkip (SSeq variable_declaration rest))) /\
    ((t' = tree /\ cmd = tail_at a p (at_cell (S n)) (RClass 9%positive) code (exit_scope n) q true) \/
     exists ix ret paid,
       rows t' = insert_at ix (division_row (quotient_key w s x y)) (rows tree) /\
       cmd = Invoke 443 (recursive_args a p w s x y) ret /\
       serve (actual i) (S paid) 0 (quotient_copy w s x y) = None /\ f = S (S paid)).

Definition division_path i origin a pending D m slot_id root_id vt cq gq tree w s x y :=
  division_reached i origin a pending D m slot_id root_id vt cq gq tree w s x y (fun _ => True).

Lemma balance_transfer : forall i origin a pending D m slot_id root_id vt cq gq tree w s x y
    (P Q : list (nat * cell) -> Prop),
  division_reached i origin a pending D m slot_id root_id vt cq gq tree w s x y P ->
  (forall N, P N -> Q N) ->
  division_reached i origin a pending D m slot_id root_id vt cq gq tree w s x y Q.
Proof.
  intros * [Earlier|Done] Transfer; [now left|].
  destruct Done as (plan & history & sigma & own & h & k & K & M & f & p & n & t' & dt' & g & A &
    B & method & j & cmd & rest & fields & Run & At & Link & Count & Table & Builder & Get & Ty &
    Other & Old & Tail).
  right. exists plan,history,sigma,own,h,k,K,M,f,p,n,t',dt',g,A,B,method,j,cmd,rest,fields.
  exact (conj Run (conj At (conj Link (conj Count (conj Table (conj Builder (conj Get
    (conj Ty (conj Other (conj (Transfer _ Old) Tail)))))))))).
Qed.

(* The fields following system_ include both trees. Updating one
   cannot disturb the prefix used by constrain and bound. *)
Definition arranged a M := exists g h cs, lookup a M = Some (Cell g (around h cs)).

Lemma arranged_fresh : forall a M j cl,
  a <> j -> arranged a M -> arranged a ((j,cl) :: M).
Proof.
  intros * Apart (g & h & cs & Old). exists g,h,cs.
  rewrite NativeCxxHeapLogic.lookup_cons_ne; assumption.
Qed.

Lemma arranged_fuel : forall a M w N,
  assign false M (NativeKernelLinearRanges.fuel_place a) w = Some N -> arranged a M -> arranged a N.
Proof.
  intros * Put (g & h & cs & Old).
  unfold assign in Put. change (root (NativeKernelLinearRanges.fuel_place a)) with a in Put. rewrite Old in Put.
  change (current (NativeKernelLinearRanges.fuel_place a) (Cell g (around h cs))) with true in Put.
  change (NativeCxxValue.path (NativeKernelLinearRanges.fuel_place a)) with [PField F_fuel_;PField F_remaining_] in Put.
  cbn [contents around field_get field_set Pos.eqb generation path_set step_get step_set] in Put.
  lazymatch type of Put with
  | (match (match ?v with _ => _ end) with _ => _ end) = _ => destruct v as [new|]
  end; [|discriminate]. injection Put as <-.
  exists g,(Surroundings (saved_context h) (saved_locals h) (saved_limits h)
    new (saved_variables h) (system_tail h) (builder_tail h)),cs.
  exact (NativeCxxHeapLogic.lookup_update_same _ _ _ _ Old).
Qed.

Lemma arranged_division : forall a M w N,
  assign true M (divisions_field a) w = Some N -> arranged a M -> arranged a N.
Proof.
  intros * Put (g & h & cs & Old).
  unfold assign in Put. change (root (divisions_field a)) with a in Put. rewrite Old in Put.
  change (NativeCxxValue.path (divisions_field a)) with [PField F_divisions_] in Put.
  cbn [current divisions_field at_cell NativeCxxValue.member version extend path_set step_get step_set
    generation contents around field_set field_get Pos.eqb] in Put.
  destruct (field_get _ _) as [old|]; [|discriminate].
  destruct (field_set _ _ _) as [tail|]; [|discriminate]. injection Put as <-.
  exists (S g),(Surroundings (saved_context h) (saved_locals h) (saved_limits h)
    (saved_fuel h) (saved_variables h) (system_tail h) tail),cs.
  exact (NativeCxxHeapLogic.lookup_update_same _ _ _ _ Old).
Qed.

Lemma arranged_append : forall a M w N,
  assign true M (variables_at a) w = Some N -> arranged a M -> arranged a N.
Proof.
  intros * Put (g & h & cs & Old).
  set (next_h := Surroundings (saved_context h) (saved_locals h) (saved_limits h)
    (saved_fuel h) w (system_tail h) (builder_tail h)).
  unfold assign in Put. change (root (variables_at a)) with a in Put. rewrite Old in Put.
  change (Some (update a (Cell (S g) (around next_h cs)) M) = Some N) in Put.
  injection Put as <-. exists (S g),next_h,cs.
  exact (NativeCxxHeapLogic.lookup_update_same _ _ _ _ Old).
Qed.

Lemma use_level : forall i origin pre base sigma own h M n K a p k r w s x y
    cq A B method j gq tree dt g pending D m slot_id root_id vt fields,
  variable_link a M D m slot_id root_id vt -> a < n ->
  fetch M (at_cell a) = Some (VObj C_Builder fields) ->
  fetch M (NativeCxxValue.member p F_type) = Some (type_value w s) ->
  root p <> a -> root p < n ->
  division_use i origin pre base sigma own h M n K a p k r w s x y
    cq A B method j gq tree dt g pending ->
  division_reached i origin a pending D m slot_id root_id vt cq gq tree w s x y (fun H =>
    debit a M r H /\ (arranged a M -> arranged a H)).
Proof.
  intros * (Table & Low & Vars) Bound Builder TypeRead Away Prior
    (N & cmd & es & saved & Put & _ & _ & Steps & At & _ & _ & Tail).
  destruct r as [|r].
  { destruct Tail as [fail ->]. left. right.
    exists base,(pre ++ es),sigma,(division_stack n k K),(frame_at a N n (has_level 0)),fail,own,saved.
    exact (conj Steps At). }
  destruct Tail as (yes & no & rest & Decl & _ & Use).
  destruct (recursive_site _ _ _ Decl) as (-> & -> & tail & ->).
  change (assign false M (NativeKernelLinearRanges.fuel_place a) (V_index r) = Some N) in Put.
  set (after := frame_at a N n (has_level (S r))).
  change (frame_at a N n (has_level (S r))) with after in Use.
  unfold division_after in Use. cbv zeta in Use.
  destruct (serve (actual i) (S (S (next after))) 0 (vector_copy x y)).
  { destruct Use as (events & entry & _ & _ & Run & _). left. left. do 6 eexists. exact Run. }
  destruct (serve (actual i) (key_clock (next after)) 0 (quotient_copy w s x y)).
  { destruct Use as (events & entry & _ & _ & Run & _). left. left. do 6 eexists. exact Run. }
  destruct Use as (before & entry & ns & res & d & result & reply & t' & dt' & L & g' &
    f & r' & u & tau & fs & trace & returned & _ & _ & _ & _ & Run & _ & _ & _ & _ &
    Change & Client & Link & Count & _).
  destruct r' as [v|err].
  2: { left. left. do 6 eexists. exact Run. }
  set (q := at_cell (quotient_cell (S (S n)))).
  set (args := quotient_in (memory after) (next after) w s x y).
  assert (Kept : variable_link a L D m slot_id root_id vt).
  { split; [exact Table|]. split; [exact Low|].
    rewrite (division_spares _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Change).
    unfold quotient_in, after, frame_at. cbn [born memory next].
    rewrite !NativeCxxLogic.fetch_there.
    - now rewrite (variable_sibling a (NativeKernelLinearRanges.fuel_place a) _ _ _ _ eq_refl eq_refl Put).
    - change (a <> S n). lia.
    - change (root (vars a)) with a. unfold quotient_cell, arg_cell. lia. }
  destruct (builder_write M N a fields (NativeKernelLinearRanges.fuel_place a) _ _
    F_fuel_ [PField F_remaining_] Builder eq_refl eq_refl Put) as (fs0 & Obj).
  assert (Current : fetch args (at_cell a) = Some (VObj C_Builder fs0)).
  { unfold args, quotient_in, after, frame_at. cbn [born memory next].
    rewrite !NativeCxxLogic.fetch_there; [exact Obj| |].
    all: change (root (at_cell a)) with a; unfold quotient_cell, arg_cell; lia. }
  assert (Read : fetch args (NativeCxxValue.member p F_type) = Some (type_value w s)).
  { unfold args, quotient_in, after, frame_at. cbn [born memory next].
    rewrite !NativeCxxLogic.fetch_there.
    - unfold fetch. change (root (NativeCxxValue.member p F_type)) with (root p).
      now rewrite (NativeUnrBufferEvidence.assign_spares _ _ _ _ _ _ Put Away).
    - change (root p <> S n). lia.
    - change (root (NativeCxxValue.member p F_type)) with (root p).
      unfold quotient_cell, arg_cell. lia. }
  assert (Get : fetch args q = Some (quotient_value w s x y)).
  { unfold args, quotient_in. apply NativeCxxLogic.fetch_here. }
  assert (Debit : debit a M (S r) args).
  { intros Fuel. unfold args, quotient_in, after, frame_at. cbn [born memory next].
    rewrite !NativeCxxLogic.fetch_there; [exact (level_read _ _ (S r) _ Fuel Put)| |].
    all: change (root (fuel_place a)) with a; unfold quotient_cell, arg_cell; lia. }
  assert (Layout : arranged a M -> arranged a args).
  { intros Old. unfold args, quotient_in, after, frame_at. cbn [born memory next].
    do 2 (apply arranged_fresh; [unfold quotient_cell, arg_cell; lia|]).
    exact (arranged_fuel _ _ _ _ Put Old). }
  destruct (successful_row _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Change) as (ix & [|] & -> & Update).
  - destruct Update as [Rows Write].
    destruct (builder_write args L a fs0 (divisions_field a) _ _ F_divisions_ []
      Current eq_refl eq_refl Write) as (fields' & New).
    assert (Loaded : fetch L q = Some (quotient_value w s x y)).
    { unfold fetch. rewrite (NativeUnrBufferEvidence.assign_spares _ _ _ _ _ (root q) Write).
      - exact Get.
      - change (quotient_cell (S (S n)) <> a). unfold quotient_cell, arg_cell. lia. }
    assert (Type' : fetch L (NativeCxxValue.member p F_type) = Some (type_value w s)).
    { unfold fetch. rewrite (NativeUnrBufferEvidence.assign_spares _ _ _ _ _
        (root (NativeCxxValue.member p F_type)) Write Away). exact Read. }
    set (stack := Automatic (root q) :: division_stack n k K).
    set (c := recursive_code a p (at_cell (S n)) (RClass 9%positive) q tail (exit_scope n)).
    pose proof (inserted_copy _ _ _ _ _ _ _ _ _ _ _ _ Link Rows) as Fit.
    destruct (recurse_text (actual i) a p (at_cell (S n)) (RClass 9%positive)
      q tail (exit_scope n) L f stack w s x y fields' Loaded New Fit) as [ret Text].
    set (call := Invoke 443 (recursive_args a p w s x y) ret).
    destruct (recursive_client i origin _ u tau own (at_clock returned f) c stack L f
      (fun _ => call) w s x y Run Client Text) as (ev & paid & final & _ & _ & _ & Through & End).
    unfold recursive_exit in Through, End.
    destruct (serve (actual i) (S f) 0 (quotient_copy w s x y)) eqn:Cost.
    { left. left. do 6 eexists. exact Through. }
    destruct (registration_link i tau own (at_clock returned f) L f c stack a final L (S (S f))
      (fun _ => call) (Normal (RVal VUnit)) cq (autos result) (blocks result) (operation result)
      (asked result) gq t' dt' g' Client End (or_introl eq_refl) Link) as (stamp & There).
    right. exists u,(((pre ++ es) ++ before ++ fs) ++ ev),tau,own,final,k,K,L,(S (S f)),p,n,t',dt',
      stamp,(autos result),(blocks result),(operation result),(asked result),call,tail,fields'.
    split; [exact Through|]. split; [exact End|]. split; [exact There|].
    split; [exact Count|]. split; [exact Kept|]. split; [exact New|].
    split; [exact Loaded|]. split; [exact Type'|]. split; [exact Away|].
    split.
    { split; [|exact (fun Old => arranged_division _ _ _ _ Write (Layout Old))].
      unfold debit. rewrite (fuel_sibling a (divisions_field a) _ _ _ _ eq_refl eq_refl Write).
      exact Debit. }
    split; [exact Decl|].
    right. exists ix,ret,f. exact (conj Rows (conj eq_refl (conj Cost eq_refl))).
  - destruct Update as [-> ->].
    right. exists u,((pre ++ es) ++ before ++ fs),tau,own,(at_clock returned f),k,K,args,f,p,n,tree,dt',
      g',(autos result),(blocks result),(operation result),(asked result).
    eexists. exists tail,fs0.
    split; [exact Run|]. split; [exact Client|]. split; [exact Link|].
    split; [exact Count|]. split; [exact Kept|]. split; [exact Current|].
    split; [exact Get|]. split; [exact Read|]. split; [exact Away|]. split; [exact (conj Debit Layout)|].
    split; [exact Decl|]. left. split; reflexivity.
Qed.

Lemma insertion_level : forall i origin pre base sigma own held M f ix a b h K index key frame t ty factors
    kind cur conversion result yes no rest cont ret op w s x y fuel cq A B method j gq tree dt pending
    D m slot gen vt stamp cs,
  variable_link a M D m slot gen vt -> a < f ->
  lookup a M = Some (Cell stamp (around h cs)) ->
  insertion_response i origin pre base sigma own held M f ix a b h K index key frame t ty factors
    kind cur conversion result yes no rest cont ret op w s x y fuel cq A B method j gq tree dt pending ->
  division_reached i origin a pending D m slot gen vt cq gq tree w s x y (fun H =>
    debit a M fuel H /\ arranged a H).
Proof.
  intros * (Table & Low & Vars) Bound Builder
    (es & entry & ns & tau & cl & _ & _ & _ & _ & _ & Run).
  unfold single_result in Run.
  destruct (serve (actual i) (S (S f)) 0 (row_need T_terms)).
  { destruct Run as (_ & Path & _). left. left. do 6 eexists. exact Path. }
  destruct Run as (_ & _ & _ & _ & _ & _ & Call & _).
  destruct Call as (k & ev & at_start & trace & rho & H & d & reply & held_cell &
    _ & _ & _ & _ & Change & _ & _ & Path & _ & _ & Charge & _ & Exit).
  destruct reply as [value|err].
  2: { left. left. do 6 eexists. exact Path. }
  pose proof (bound_normal _ _ _ _ _ _ Charge) as Accepted.
  destruct Exit as (more & saved & _ & [(_ & _ & _ & At & Started)|(e & Invalid & _)]);
    [|rewrite Accepted in Invalid; discriminate].
  destruct Started as (old & nextk & requests0 & current & st & Old & _ & _ & _ & _ & _ & _ & Keep & Run).
  assert (Previous : lookup a ((f,Cell 1 (enc_expression [(ix,1%Z)] 0)) :: M) =
    Some (Cell stamp (around h cs))).
  { rewrite NativeCxxHeapLogic.lookup_cons_ne; [exact Builder|lia]. }
  pose proof (bound_spares _ _ _ _ _ _ _ Previous Change) as Same.
  destruct Change as (g & rows0 & Changed & Time).
  cbn [next] in Time. cbn [memory] in Same.
  rewrite NativeCxxLogic.fetch_there in Same by exact (Nat.lt_neq _ _ Bound).
  pose proof (running_below _ _ _ _ _ _ _ _ At) as Below.
  pose proof (Below _ _ Old) as TermBound.
  cbn [memory] in Changed.
  assert (Now : lookup a H = Some (Cell g (around h rows0))).
  { rewrite Changed. exact (NativeCxxHeapLogic.lookup_update_same _ _ _ _ Previous). }
  pose proof (NativeCxxHeapLogic.fetch_cell _ _ _ _ Now) as Get.
  pose proof (proj1 (proj2 Keep)) as Term.
  set (p := prim_at (at_cell b) (generation old)).
  set (N := (S d,Cell 0 (VPtr (Some p))) :: H).
  assert (New : fetch N (at_cell a) = Some (around h rows0)).
  { unfold N. rewrite NativeCxxLogic.fetch_there; [exact Get|exact (Nat.lt_neq _ _ (Below _ _ Now))]. }
  change (fetch N (at_cell b) = Some (enc_of_term (Syntax.Prim op w s [x;y]))) in Term.
  assert (Other : b <> a).
  { intros ->. rewrite New in Term. discriminate. }
  assert (Prim : fetch N p = Some (NativeKernelLinear.enc_prim op w s [x;y])).
  { unfold p, prim_at. eapply NativeCxxLogic.fetch_extend with
      (v := VAlt 3 (NativeKernelLinear.enc_prim op w s [x;y])).
    - change (lookup b N = Some old). unfold N.
      rewrite NativeCxxHeapLogic.lookup_cons_ne; [exact Old|lia].
    - eapply NativeCxxLogic.fetch_member; [exact Term|reflexivity].
    - reflexivity. }
  eapply balance_transfer with (P := fun post =>
    debit a N fuel post /\ (arranged a N -> arranged a post)).
  2: { intros post [Paid KeepLayout]. split.
       2: { apply KeepLayout. unfold N. apply arranged_fresh.
            - exact (Nat.lt_neq _ _ (Below _ _ Now)).
            - exists g,h,rows0. exact Now. }
       intros Fuel. apply Paid. unfold N.
       rewrite NativeCxxLogic.fetch_there by exact (Nat.lt_neq _ _ (Below _ _ Now)).
       unfold fetch in Fuel |- *. change (root (fuel_place a)) with a in Fuel |- *.
       rewrite Builder in Fuel. rewrite Now. exact Fuel. }
  eapply use_level; [ | |exact New|exact (proj1 (primitive_parts _ _ _ _ _ _ _ Prim))|exact Other| |exact Run].
  - split; [exact Table|]. split; [exact Low|].
    unfold N. rewrite NativeCxxLogic.fetch_there; [now rewrite Same|change (a <> S d); lia].
  - change (a < selector_clock (S d) op). unfold selector_clock. destruct op; lia.
  - change (b < selector_clock (S d) op). unfold selector_clock. destruct op; lia.
Qed.

(* This is the response produced by first_pair and next_pair. The
   selected variable-table walk fixes the storage at the next call
   even when this invocation allocated and rotated a new node. *)
Theorem registration_level : forall i origin pre base sigma own h M n K a idx addr frame t ty factors
    kind cur conversion result yes no rest cont ret ix w s op x y fuel
    cq A B method j gq tree dt pending C D m action part slot gen vt resume stack xs,
  let u := Syntax.Prim op w s [x;y] in
  variable_link a M D m slot gen vt ->
  fetch M (at_cell addr) = Some (enc_typed w s u) ->
  fetch M (at_cell idx) = Some (V_index ix) -> fits_index ix ->
  registration_response i origin pre base sigma own h M n K a idx addr frame t ty factors
    kind cur conversion result yes no rest cont ret ix w s op x y fuel
    cq A B method j gq tree dt pending C D m action part slot gen vt resume stack xs ->
  exit_early i origin \/
  exists D' m' vt',
    rows vt' <> [] /\
    ((D' = D /\ m' = m /\ vt' = vt) \/
     exists at_ix, m' = S m /\ cells vt' = insert_at at_ix m (cells vt) /\
       rows vt' = insert_at at_ix (enc_typed w s u,V_index ix) (rows vt)) /\
    division_reached i origin a pending D' m' slot gen vt' cq gq tree w s x y (fun H =>
      debit a M fuel H /\ arranged a H).
Proof.
  intros * (Table & Below & Map) Key Index Fit Response.
  unfold registration_response in Response. cbv zeta in Response. fold u in Response.
  destruct (registration_result i n xs u) as [[f [r|err]] cost].
  2: { destruct Response as (es & N & entry & g & _ & _ & Through & _).
       left. left. do 6 eexists. exact Through. }
  destruct Response as (es & N & entry & g & _ & _ & _ & _ & _ &
    fs & saved & _ & _ & Path & Ready & _ & _ & Tail).
  unfold granted in Path, Ready, Tail.
  destruct (serve (actual i) f 0 (term_cost u)) as [err|].
  { left. left. do 6 eexists. exact Path. }
  destruct Tail as [Append Copy].
  destruct (registered_variables _ _ _ _ Append) as [Keep Outside].
  destruct Copy as (_ & stamp & layout & cs & Builder & vg & ms & y0 & earlier & notes & res & d &
    policy & qs & last & extra & P & nf & answer & trace & tau & held &
    Stop & Walk & Split & Result & Done & _ & _ & _ & _ & Entry & _ & _ & Reply & _ & _ &
    _ & _ & _ & Steps & Seen & Exit).
  destruct answer as [v|e].
  2: { left. left. do 6 eexists. exact Steps. }
  assert (Apart : forall cell v, fetch M (at_cell cell) = Some v ->
      step_get (PField F_variables_) v = None -> cell <> a).
  { intros cell value0 Read Absent ->. unfold fetch in Read, Map.
    change (root (vars a)) with a in Map. change (root (at_cell a)) with a in Read.
    destruct (lookup a M) as [[tag base0]|]; [|discriminate].
    injection Read as ->. cbn [current vars at_cell NativeCxxValue.member
      version NativeCxxValue.path app contents path_get] in Map.
    rewrite Absent in Map. discriminate. }
  pose proof (Apart _ _ Key eq_refl) as KeyAway.
  pose proof (Apart _ _ Index eq_refl) as IndexAway.
  pose proof (running_below _ _ _ _ _ _ _ _ Ready) as Old.
  set (L := (S f,Cell 0 (enc_of_term u)) :: N).
  assert (Live : variable_link a L D m slot gen vt).
  { split; [exact Table|]. split; [exact Below|]. unfold L.
    rewrite NativeCxxLogic.fetch_there; [now rewrite Keep|exact (Nat.lt_neq _ _ (Old _ _ Builder))]. }
  assert (Key' : fetch L (at_cell addr) = Some (enc_typed w s u)).
  { rewrite <- (Outside (at_cell addr) KeyAway) in Key. unfold L.
    rewrite NativeCxxLogic.fetch_there;
      [exact Key|exact (Nat.lt_neq _ _ (NativeCxxLogic.fetch_root _ _ _ _ Key Old))]. }
  assert (Index' : fetch L (at_cell idx) = Some (V_index ix)).
  { rewrite <- (Outside (at_cell idx) IndexAway) in Index. unfold L.
    rewrite NativeCxxLogic.fetch_there;
      [exact Index|exact (Nat.lt_neq _ _ (NativeCxxLogic.fetch_root _ _ _ _ Index Old))]. }
  destruct (record_return _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Live (running_below _ _ _ _ _ _ _ _ Entry) Key' (not_eq_sym KeyAway) Index' Fit
    Stop Walk (conj Split (conj Result Done)) Reply)
    as (final & t' & exit & version & _ & _ & Link & Nonempty & More).
  right. exists (memory (blocks final)),(next (blocks final)),t'.
  split; [exact (Nonempty v eq_refl)|]. split.
  - destruct More as [(Same & -> & _)|(j' & Clock & Cells & Rows & _)].
    + left. now rewrite Same.
    + right. exists j'. exact (conj Clock (conj Cells Rows)).
  - destruct Exit as (stamp' & layout' & New & Call).
    pose proof (running_below _ _ _ _ _ _ _ _ Seen) as Bound.
    eapply balance_transfer with (P := fun H => debit a P fuel H /\ arranged a H).
    + eapply insertion_level; [exact Link|exact (Bound _ _ New)|exact New|exact Call].
    + intros post [Paid Layout]. split; [|exact Layout]. intros Fuel. apply Paid.
      assert (AtL : lookup a L = Some (Cell stamp (around layout cs))).
      { unfold L. rewrite NativeCxxHeapLogic.lookup_cons_ne; [exact Builder|].
        exact (Nat.lt_neq _ _ (Old _ _ Builder)). }
      destruct (recorded_view _ _ _ _ _ _ _ _ _ _ _ (running_below _ _ _ _ _ _ _ _ Entry)
        AtL Key' (result_writes _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reply)) as (_ & _ & Stayed & _).
      rewrite Stayed. unfold L.
      rewrite NativeCxxLogic.fetch_there by exact (Nat.lt_neq _ _ (Old _ _ Builder)).
      now rewrite (fuel_sibling a (variables_at a) _ _ _ _ eq_refl eq_refl Append).
Qed.

(* Existing clients can forget the fuel component. *)
Lemma use_path : forall i origin pre base sigma own h M n K a p k r w s x y
    cq A B method j gq tree dt g pending D m slot_id root_id vt fields,
  variable_link a M D m slot_id root_id vt -> a < n ->
  fetch M (at_cell a) = Some (VObj C_Builder fields) ->
  fetch M (NativeCxxValue.member p F_type) = Some (type_value w s) ->
  root p <> a -> root p < n ->
  division_use i origin pre base sigma own h M n K a p k r w s x y
    cq A B method j gq tree dt g pending ->
  division_path i origin a pending D m slot_id root_id vt cq gq tree w s x y.
Proof.
  intros * Table Bound Get TypeRead Away Prior Use. unfold division_path.
  eapply balance_transfer; [eapply use_level; eassumption|intros; exact I].
Qed.

Lemma insertion_path : forall i origin pre base sigma own held M f ix a b h K index key frame t ty factors
    kind cur conversion result yes no rest cont ret op w s x y fuel cq A B method j gq tree dt pending
    D m slot gen vt stamp cs,
  variable_link a M D m slot gen vt -> a < f ->
  lookup a M = Some (Cell stamp (around h cs)) ->
  insertion_response i origin pre base sigma own held M f ix a b h K index key frame t ty factors
    kind cur conversion result yes no rest cont ret op w s x y fuel cq A B method j gq tree dt pending ->
  division_path i origin a pending D m slot gen vt cq gq tree w s x y.
Proof.
  intros * Table Bound Get Call. unfold division_path.
  eapply balance_transfer; [eapply insertion_level; eassumption|intros; exact I].
Qed.

Theorem registration_path_step : forall i origin pre base sigma own h M n K a idx addr frame t ty factors
    kind cur conversion result yes no rest cont ret ix w s op x y fuel
    cq A B method j gq tree dt pending C D m action part slot gen vt resume stack xs,
  let u := Syntax.Prim op w s [x;y] in
  variable_link a M D m slot gen vt ->
  fetch M (at_cell addr) = Some (enc_typed w s u) ->
  fetch M (at_cell idx) = Some (V_index ix) -> fits_index ix ->
  registration_response i origin pre base sigma own h M n K a idx addr frame t ty factors
    kind cur conversion result yes no rest cont ret ix w s op x y fuel
    cq A B method j gq tree dt pending C D m action part slot gen vt resume stack xs ->
  exit_early i origin \/
  exists D' m' vt',
    rows vt' <> [] /\
    ((D' = D /\ m' = m /\ vt' = vt) \/
     exists at_ix, m' = S m /\ cells vt' = insert_at at_ix m (cells vt) /\
       rows vt' = insert_at at_ix (enc_typed w s u,V_index ix) (rows vt)) /\
    division_path i origin a pending D' m' slot gen vt' cq gq tree w s x y.
Proof.
  intros * Table Key Index Fit Response.
  destruct (registration_level i origin pre base sigma own h M n K a idx addr frame t ty factors
    kind cur conversion result yes no rest cont ret ix w s op x y fuel
    cq A B method j gq tree dt pending C D m action part slot gen vt resume stack xs
    Table Key Index Fit Response) as [Early|(D' & m' & vt' & Size & Change & Done)]; [now left|].
  right. exists D',m',vt'. split; [exact Size|]. split; [exact Change|]. unfold division_path.
  eapply balance_transfer; [exact Done|intros; exact I].
Qed.
