(* A call from Builder::value uses the monomial's existing factors.
   Its variable lookup and registration stay on the same host course. *)
From Stdlib Require Import List String Bool ZArith Arith Lia Sorting.Sorted.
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
From CppL Require Linear Syntax NativeCxxLogic NativeCxxHeapLogic NativeKernelLinear NativeKernelTrees NativeKernelValues
  NativeUnrBufferEndpoint NativeUnrBufferHost NativeUnrBufferEvidence NativeKernelLinearRanges
  NativeUnrBufferJoin NativeUnrBufferAgreement NativeUnrBufferSteps NativeUnrBufferSource NativeUnrBufferClient
  NativeCxxOperands NativeUnrMarks NativeUnrRun NativeUnrRunWithin NativeUnrSource NativeUnrTableDispatch
  NativeUnrTableInsert NativeUnrTableStack NativeUnrTableStable NativeKernelLinearValues NativeUnrOpaque
  NativeCxxInteger NativeCxxMaps NativeUnrTableBound NativeKernelSubtractDiagnostic.
From CppL Require Import NativeUnrTablePathStep NativeUnrTablePathRecurse NativeUnrTablePathFind
  NativeUnrTablePathMove NativeUnrTablePathEmplace NativeUnrTablePathWrite NativeUnrTablePathRepeat.
From CppL Require NativeKernelLinearConstraints NativeKernelLinearMembers.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation source i pi := (course drawing reply event count (stepping i) pi).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Abbreviation host_walk := (walk NativeUnrBufferEndpoint.point event NativeUnrBufferEndpoint.stepP).

Definition borrowed ty q := ArgumentsAt ty q Return.
Definition borrow_call a ty q k := Invoke 443 [RLoc (at_cell a);RLoc ty;RLoc q] k.

Local Ltac first_command :=
  lazymatch goal with |- paired ?c ?K ?s ?last ?F ?u =>
    let cmd := eval hnf in c in change (paired cmd K s last F u)
  end.

Lemma borrow_entry : forall a ty q k K M n w s u rest,
  kernel_function 443 = Some (variable_method rest) ->
  fetch M ty = Some (type_value w s) ->
  exists read,
    paired (borrow_call a ty q k) K (State M n)
      (Peek q read) (Caller k :: K) (State M n) /\
    read (single_factor u) = variable_body a (borrowed ty q) rest.
Proof.
  intros * Site Ty.
  pose proof (NativeUnrRunWithin.entered_function _ _ 0%N [RLoc (at_cell a);RLoc ty;RLoc q] Site) as Entry.
  cbn [NativeUnrMarks.variant] in Entry.
  eexists. split.
  - first_command. refine (paired_step _ _ _ (Action Control) _ _ _ _ _ _ _ _ eq_refl _);
      [split; [reflexivity|intros; split; first [exact I|reflexivity]]|intros E pick; reflexivity|].
    rewrite Entry. first_command. eapply paired_peek; [exact Ty|intros; discriminate|].
    first_command. apply paired_rest.
  - reflexivity.
Qed.

Lemma borrow_client : forall i origin plan history sigma own h k K M n
    a D m slot gen vt cq gq t dt g A B method j ty q w s u,
  carrying i origin plan history sigma own h (borrow_call a ty q k) K M n
    a 0 D m slot gen vt cq gq t dt g A B method j ->
  fetch M ty = Some (type_value w s) -> fetch M q = Some (single_factor u) ->
  NativeCxxValue.path q <> [] ->
  exists rest es saved,
    kernel_function 443 = Some (variable_method rest) /\ requests es = [] /\
    let cmd := variable_body a (borrowed ty q) rest in
    host_walk (at_host i sigma own h (borrow_call a ty q k) K) es
      (at_host i sigma own saved cmd (Caller k :: K)) /\
    carrying i origin plan (history ++ es) sigma own saved cmd (Caller k :: K) M n
      a 0 D m slot gen vt cq gq t dt g A B method j.
Proof.
  intros * (Run & At & Link & Count & Live) Ty Get Path.
  destruct variable_method_site as [rest Site].
  destruct (borrow_entry a ty q k K M n w s u rest Site Ty) as (read & Start & Bind).
  destruct (Start i sigma own h At) as (es & saved & Cost & Walk & Steps & Seen).
  assert (Free : NativeUnrBufferHost.whole own q = false).
  { unfold NativeUnrBufferHost.whole. destruct (NativeCxxValue.path q); [contradiction|apply andb_false_r]. }
  destruct (fresh_peek i sigma own saved q read (Caller k :: K) (State M n) _ Get Free Seen)
    as (Step & Ready & More).
  rewrite Bind in Step,Ready,More.
  exists rest,(es ++ [Action Access]),saved. split; [exact Site|]. split.
  { unfold requests in *. rewrite flat_map_app,Cost. reflexivity. }
  split; [eapply walks_together; [exact Walk|econstructor; [exact More|constructor]]|].
  split.
  { apply keep_course; [|intros [Bad|Bad]; discriminate].
    eapply course_app; [exact (proj1 Run)|]. eapply course_app; [exact (Steps _)|].
    econstructor; [exact (Step _)|constructor]. }
  split; [exact Ready|]. split; [|exact (conj Count Live)].
  pose proof (projected_view i sigma (fun _ => borrow_call a ty q k) K own h M n (Normal (RVal VUnit)) At) as View.
  assert (Tidy : NativeUnrBufferHost.tidy (actual i) own h)
    by (destruct At as ([_ Reader] & _); inversion Reader; assumption).
  exact (running_link _ _ _ _ _ _ _ _ _ _ _ _ _ _ Link Ready
    (linked_view _ _ _ _ _ _ _ _ _ Link Tidy View)).
Qed.

Definition after_selected a arg n f tail ix (env : links) :=
  run_statement variable_kind None (firstn 4 env ++ skipn 2 (locals_at a arg n f ix))
    tail (fun _ => done CNext).
Definition registration_command a arg n f ix cv res yes no rest :=
  let frame := at_cell (S n) in let t := RClass 9%positive in
  let ty := type_ref arg in let factors := factors_ref arg in
  let follow := variable_tail variable_kind None (SSeq (division_selection cv res yes no) SSkip)
    (after_selected a arg n f rest ix) in
  register_code a (at_cell ix) (at_cell f) frame t ty factors
    (fun _ => after_register a (at_cell ix) (at_cell f) frame t ty factors variable_kind None
      follow (index_exit (after_args arg) n)).

Lemma reached_registration : forall a arg n f tail ix,
  kernel_function 443 = Some (variable_method (SSeq find_stmt (index_code tail))) ->
  exists cv result yes no rest,
    registered_at a arg n f tail ix = registration_command a arg n f ix cv result yes no rest.
Proof.
  intros * Site.
  assert (At : exists cv result yes no rest,
    kernel_function 443 = Some (variable_method
      (SSeq find_stmt (index_code (SSeq (division_selection cv result yes no) rest)))) /\
    registered_at a arg n f (SSeq (division_selection cv result yes no) rest) ix =
      registration_command a arg n f ix cv result yes no rest).
  { let decl := eval vm_compute in (kernel_function 443) in
    change (kernel_function 443) with decl.
    do 5 eexists. split; [reflexivity|].
    unfold registered_at,registration_command,register_code,after_register,variable_tail,after_selected,run_statement.
    remember NativeUnrRun.kernel_marks as marks. reflexivity. }
  destruct At as (c & r & y & b & rest & At & Code).
  rewrite At in Site. injection Site as <-.
  do 5 eexists. exact Code.
Qed.

Lemma matching_names : forall vt t,
  covered vt t -> exists names, incl (rows t) names /\ List.length names <= List.length (rows vt).
Proof.
  intros * Before. exists (division_names_for vt). split; [exact Before|].
  unfold division_names_for. rewrite !map_length. apply Nat.le_refl.
Qed.

(* The caller has already consumed its own interval of choices.
   Rejoin it to the very body selected at registration, retaining
   the source and table traces and the remaining choices. *)
Lemma registered_from : forall i origin pre base begin initial a D m action part slot gen vt
    addr idx w s u ix,
  through_call i origin (table_reply i base) pre begin ->
  registered_variable i begin [] initial a D m action part slot gen vt addr idx w s u ix ->
  registered_variable i origin pre initial a D m action part slot gen vt addr idx w s u ix.
Proof.
  intros * Prefix [Early|Reached].
  - left. destruct Early as (trail & plan & sigma & own & h & K & st & e & Walk & Run & Seen).
    exists trail,(combine_turns begin base plan),sigma,own,h,K,st,e.
    split; [exact Walk|]. split; [|exact Seen].
    exact (join_same _ _ _ _ _ _ _ _ Prefix Run ltac:(intros [Bad|Bad]; discriminate)).
  - right. destruct Reached as (trail & plan & sigma & own & h & k & K & L & c & es & tau &
      saved & N & f & r & final & vt' & physical & events & Walk & Enter & At & Return & Complete).
    assert (Live : ~ lost (tau, ends (fun _ : rv => k) K (State N f) r))
      by (destruct r; intros [Bad|Bad]; discriminate).
    exists trail,(combine_turns begin base plan),sigma,own,h,k,K,L,c,es,tau,saved,N,f,r,final,vt',physical,events.
    split; [exact Walk|]. split.
    { exact (join_same _ _ _ _ _ _ _ _ Prefix Enter ltac:(intros [Bad|Bad]; discriminate)). }
    split; [exact At|]. split.
    { rewrite <- app_assoc. exact (join_same _ _ _ _ _ _ _ _ Prefix Return Live). }
    intros A. destruct (Complete A) as (Long & Call & Rest).
    split; [exact Long|]. split; [|exact Rest].
    apply keep_course; [|exact Live].
    refine (proj1 (proj2 (proj2 Call) _ _)).
    pose proof (proj1 (proj2 (course_interval _ _ _ _ _ (proj1 Enter)
      ltac:(intros [Bad|Bad]; discriminate)))) as Low.
    intros z [Bound _]. unfold table_reply,reply_at.
    cbn [NativeCxxOrderBridge.turning turn]. unfold combine_turns.
    rewrite (proj2 (Nat.ltb_ge _ _) (Nat.le_trans _ _ _ Low Bound)). reflexivity.
Qed.

Definition borrowed_insertion i origin a D m slot gen vt cq gq t w s u :=
  exists plan history sigma own h K M c ty q n f tail dt g A B method j xs es events saved cv res yes no rest,
    let cmd := on_miss a (borrowed ty q) n f (index_code tail) in
    let ix := S c in
    let reg := registration_command a (borrowed ty q) n f ix cv res yes no rest in
    let after := at_host i sigma own saved reg (Automatic ix :: K) in
    carrying i origin plan history sigma own h cmd K M c a 0 D m slot gen vt cq gq t dt g A B method j /\
    fetch M (variables_at a) = Some (variables xs) /\ fits_index (List.length xs) /\
    requests es = [] /\ requests events = [] /\
    walk NativeUnrBufferEndpoint.point event NativeUnrBufferEndpoint.stepP
      (at_host i sigma own h cmd K) events after /\
    carrying i origin plan (history ++ es) sigma own saved reg (Automatic ix :: K) (new_local M ix xs)
      (S ix) a 0 D m slot gen vt cq gq t dt g A B method j /\
    registered_variable i origin (history ++ es) after a D m method j slot gen vt f ix w s u (List.length xs).

Definition borrowed_progress i origin a D m slot gen vt cq gq t w s u :=
  ended_early i origin \/ delivered i origin full_message \/
  index_returned i origin a 0 D m slot gen vt cq gq t \/
  borrowed_insertion i origin a D m slot gen vt cq gq t w s u.

(* Once the actual register_code is reached, the prefix for the
   physical registration is empty. Neither map can have changed. *)
Lemma borrow_miss : forall i origin plan history sigma own h K M c
    a D m slot gen vt cq gq t dt g A B method j ty q n f tail
    w s op x y ds L G fuel St,
  let arg := borrowed ty q in let u := Syntax.Prim op w s [x;y] in
  let cmd := on_miss a arg n f (index_code tail) in
  owed i -> covered vt t ->
  carrying i origin plan history sigma own h cmd K M c a 0 D m slot gen vt cq gq t dt g A B method j ->
  kernel_function 443 = Some (variable_method (SSeq find_stmt (index_code tail))) ->
  NativeKernelLinear.builder_at M a ds L G fuel St ->
  fetch M (at_cell f) = Some (enc_typed w s u) ->
  fetch M ty = Some (type_value w s) -> root ty <> a -> root ty <> f ->
  fetch M q = Some (single_factor u) -> root q <> a -> root q <> f ->
  Syntax.int_ty_ok w s = true -> NativeKernelTrees.term_fits x -> NativeKernelTrees.term_fits y ->
  (op = Syntax.OQuot \/ op = Syntax.ORem) ->
  follows i origin a m slot gen vt cq gq t /\
  borrowed_progress i origin a D m slot gen vt cq gq t w s u.
Proof.
  intros * Ow Names Current Site Builder Key Ty Away Other Factor QA QF OK X Y Ops.
  destruct (proj1 (proj2 (proj2 (proj2 Current)))) as (xs & Get & _).
  set (ix := S c). set (N := new_local M ix xs). set (F := Automatic ix :: K).
  set (charge := registered_at a arg n f tail ix).
  destruct (index_prefix i origin plan history sigma own h K M c
    a 0 D m slot gen vt cq gq t dt g A B method j arg n f tail xs charge
    Current Get (fun _ => resting _ _))
    as [Full|(Fits & _ & es & events & saved & Quiet & Free & Prefix & Live)].
  { split; right; left; now apply finish_full. }
  destruct (reached_registration a arg n f tail ix Site) as (cv & res & yes & no & rest & Code).
  unfold charge in Live,Prefix. rewrite Code in Live,Prefix.
  set (reg := registration_command a arg n f ix cv res yes no rest).
  pose proof (running_below _ _ _ _ _ _ _ _ (proj1 (proj2 Current))) as Low.
  assert (Extend : NativeCxxLogic.extends M N).
  { unfold N,new_local. eapply NativeCxxLogic.extends_cons; [apply NativeCxxLogic.extends_refl|exact Low|lia]. }
  assert (Still : NativeKernelLinear.builder_at N a ds L G fuel St)
    by (eapply NativeKernelLinearConstraints.builder_at_extends; eassumption).
  pose proof (next_with_names i origin plan (history ++ es) sigma own saved reg F N (S ix)
    a D m slot gen vt cq gq t dt g A B method j Ow Live (matching_names _ _ Names)) as Next.
  destruct (Next plan [] sigma own saved N (S ix) F f ix (at_cell (S n)) (RClass 9%positive)
    ty q variable_kind None cv res yes no SSkip (after_selected a arg n f rest ix) (index_exit Return n)
    (List.length xs) w s op x y (enc_of_term u) ds L G fuel St [] method j TReturn []
    ltac:(constructor) (proj1 (proj2 Live)) Still (NativeCxxLogic.fetch_extends _ _ _ _ Key Extend)
    (NativeCxxLogic.fetch_here _ _ _ [] _) Fits (NativeCxxLogic.fetch_extends _ _ _ _ Ty Extend)
    Away Other (NativeCxxLogic.fetch_extends _ _ _ _ Factor Extend) QA QF OK X Y Ops)
    as [[Changed _]|[[Changed _]|(ys & _ & Table & _ & Attempt & _ & End)]].
  - exfalso. apply Changed. exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Live)))))).
  - destruct Live as (_ & Seen & Link & _).
    pose proof (projected_view i sigma (fun _ => reg) F own saved N (S ix) (Normal (RVal VUnit)) Seen) as View.
    assert (Tidy : NativeUnrBufferHost.tidy (actual i) own saved)
      by (destruct Seen as ([_ Read] & _); inversion Read; assumption).
    exfalso. apply Changed. exact (map_fetch _ _ _ _ _ (linked_view _ _ _ _ _ _ _ _ _ Link Tidy View)).
  - split; [exact (follow_lookup _ _ _ _ _ _ _ _ _ _ Ow Names End)|].
    right. right. right.
    exists plan,history,sigma,own,h,K,M,c,ty,q,n,f,tail,dt,g,A,B,method,j,xs,es,events,saved,cv,res,yes,no,rest.
    split; [exact Current|]. split; [exact Get|]. split; [exact Fits|]. split; [exact Quiet|].
    split; [exact Free|]. split; [exact Prefix|]. split; [exact Live|].
    eapply registered_from; [exact (proj1 Live)|].
    eapply registration_write; [exact (proj1 (proj2 Table))|exact Attempt].
Qed.

Local Abbreviation frame_heap a M n := (memory (frame_at a M n true)).
Local Ltac start_command :=
  lazymatch goal with |- passage _ _ (Running ?cmd _ _) _ =>
    let c := eval hnf in cmd in change cmd with c end.
Local Ltac advance :=
  refine (pass_control _ _ _ _ _ _ _ _);
    [split; [reflexivity|intros; exact (conj I eq_refl)]|intros; reflexivity|].

(* Unlike a call with a temporary vector, this returns to the caller
   immediately after the scope destructor restores the fuel. *)
Lemma return_reference : forall E a n L r N f key d z vg k K resume selected ix,
  let M := (f,Cell 0 key) :: frame_heap a L n in
  let F := Automatic d :: Automatic f :: short_stack n (Caller k :: K) in
  let c := S (S d) in
  a < n -> NativeKernelLinear.level_at L a r ->
  assign false L (NativeKernelLinearRanges.fuel_place a) (raised_fuel r) = Some N ->
  hit_index Return n resume ->
  fetch (holding M d z vg a) (NativeCxxValue.member selected F_second) = Some (V_index ix) ->
  NativeCxxValue.path (NativeCxxValue.member selected F_second) <> [] ->
  passage E [] (Running (resume (RLoc selected)) F (State (holding M d z vg a) c))
    (Running (k (as_index ix)) K (State N c)).
Proof.
  intros * Low Level Put Next Read Path. destruct (Next selected) as (load & Head & Tail). rewrite Head.
  eapply pass_inside_load; [exact Read|reflexivity|exact Path|]. rewrite Tail.
  unfold F,holding,M. apply pass_leave,pass_leave. unfold short_stack.
  start_command. advance. advance. unfold close_scope.
  refine (passage_join E [] _ _ [] _ (release_fuel E a _ n _ r c _ _ Low Level Put) _).
  advance. unfold frame_at. cbn [born memory next]. apply pass_leave.
  start_command. advance. apply resting.
Qed.

Lemma borrow_hit : forall i origin plan history sigma own h k K a n L r f key d z vg resume
    D m slot gen vt cq gq t dt g A B method j,
  let M := (f,Cell 0 key) :: frame_heap a L n in
  let F := Automatic f :: short_stack n (Caller k :: K) in let c := S (S d) in
  owed i -> covered vt t -> a < n -> n < f -> f < d ->
  NativeKernelLinear.level_at L a r -> (Z.of_nat (S r) < 4294967296)%Z ->
  z < List.length (cells vt) -> named_variables vt -> hit_index Return n resume ->
  map_at T_variables (rows vt) vg (State M d) (vars a) ->
  carrying i origin plan history sigma own h (found_key d resume) (Automatic d :: F)
    (holding M d z vg a) c a 0 D m slot gen vt cq gq t dt g A B method j ->
  index_returned i origin a 0 D m slot gen vt cq gq t /\ follows i origin a m slot gen vt cq gq t.
Proof.
  intros * Ow Names Low Higher Later Level Small Valid Named Next Map Active.
  destruct (nth_error (cells vt) z) as [node|] eqn:Here;
    [|apply nth_error_None in Here; lia].
  assert (Apart : a <> d) by lia.
  destruct (variable_arrow i origin history plan sigma own h resume F M d z vg a 0
    D m slot gen vt cq gq t dt g A B method j node Map Apart Here Active A method j)
    as (steps & qs & Arrow & Clear & Empty & Price & (Run & At & Link & Count & Live) & NextLink).
  destruct Live as ((Slot & Nodes & Balanced) & Below & Vars).
  destruct (chosen_index _ _ _ _ _ _ _ _ Nodes Map Here Apart Named)
    as (ix & Physical & Source).
  pose proof (index_reads (actual i) _ _ _ _ Below Physical) as Read.
  destruct (level_raise _ _ _ Level) as [N Put].
  set (selected := row_at (stamped vg (vars a)) z).
  set (cmd := resume (RLoc selected)).
  pose proof (return_reference (actual i) a n L r N f key d z vg k K resume selected ix
    Low Level Put Next Source ltac:(discriminate)) as Text.
  rewrite (fuel_restored _ Small) in Put.
  destruct (client_progress i origin (history ++ qs) plan sigma own (at_clock h c) cmd (Automatic d :: F)
    (holding M d z vg a) c k K (State N c) (Normal (as_index ix)) [] Run At Text)
    as (es & events & final & Free & Quiet & Walk & Path & Seen).
  pose proof (projected_view i sigma (fun _ => cmd) (Automatic d :: F) own (at_clock h c)
    (holding M d z vg a) c (Normal (RVal VUnit)) At) as View.
  assert (Tidy : NativeUnrBufferHost.tidy (actual i) own (at_clock h c))
    by (destruct At as ([_ Reader] & _); inversion Reader; assumption).
  pose proof (linked_view _ _ _ _ _ _ _ _ _ Link Tidy View) as Current.
  destruct (pop_builder a t g M c 0 D m slot gen vt d _ Apart Current Count
    (conj (conj Slot (conj Nodes Balanced)) (conj Below Vars))) as (View1 & Count1 & Live1).
  destruct (pop_builder a t g (frame_heap a L n) c 0 D m slot gen vt f _
    ltac:(lia) View1 Count1 Live1) as (View2 & Count2 & Live2).
  unfold frame_at in View2,Count2,Live2. cbn [born memory next] in View2,Count2,Live2.
  destruct (pop_builder a t g L c 0 D m slot gen vt (S n) _
    ltac:(lia) View2 Count2 Live2) as (View3 & Count3 & Live3).
  destruct (restore_builder _ _ _ _ _ _ _ _ _ _ _ _ _ _ Low Put View3 Count3 Live3)
    as (Loaded & Now & Variables).
  assert (Back : carrying i origin plan ((history ++ qs) ++ es) sigma own final (k (as_index ix)) K N c
      a 0 D m slot gen vt cq gq t dt g A B method j).
  { split; [exact Path|]. split; [exact Seen|]. split; [|exact (conj Now Variables)].
    exact (running_link _ _ _ _ _ _ _ _ _ _ _ _ _ _ Link Seen Loaded). }
  split.
  { exists plan,(history ++ qs),sigma,own,(at_clock h c),resume,F,M,d,dt,g,A,B,method,j,z,vg,node,ix,L,(S r),N,
       es,events,final,k,K.
    split; [exact Here|]. split; [exact Read|]. split; [exact Source|]. split.
    - exact (conj Run (conj At (conj Link (conj Count (conj (conj Slot (conj Nodes Balanced)) (conj Below Vars)))))).
    - split; [exact Put|]. split; [exact (proj2 (NativeKernelLinearMembers.level_assigned _ _ _ _ Put))|].
      exact (conj Free (conj Quiet (conj Walk Back))). }
  right. right. exists D,m,vt,t,plan,((history ++ qs) ++ es),sigma,own,final,(k (as_index ix)),K,N,c,dt,g,A,B,method,j.
  split; [repeat split; [apply Nat.le_refl|apply incl_refl..]|].
  split; [exact Names|]. split; [exact Back|].
  eapply next_with_names; [exact Ow|exact Back|now apply matching_names].
Qed.

Lemma borrow_lookup : forall i origin plan history sigma own h k K a n L r f ty q tail
    w s op x y ds limits G St D m slot gen vt cq gq t dt g A B method j,
  let arg := borrowed ty q in let u := Syntax.Prim op w s [x;y] in
  let M := (f,Cell 0 (enc_typed w s u)) :: frame_heap a L n in
  let F := Automatic f :: short_stack n (Caller k :: K) in
  let after := found_after a arg n tail w s u f in
  owed i -> covered vt t -> a < n -> n < f ->
  NativeKernelLinear.level_at L a r ->
  kernel_function 443 = Some (variable_method (SSeq find_stmt tail)) ->
  NativeKernelLinear.builder_at M a ds limits G r St ->
  fetch M ty = Some (type_value w s) -> root ty <> a -> root ty <> f ->
  fetch M q = Some (single_factor u) -> root q <> a -> root q <> f ->
  Syntax.int_ty_ok w s = true -> NativeKernelTrees.term_fits x -> NativeKernelTrees.term_fits y ->
  (op = Syntax.OQuot \/ op = Syntax.ORem) ->
  carrying i origin plan history sigma own h (find_call a f after) F M (S f)
    a 0 D m slot gen vt cq gq t dt g A B method j ->
  follows i origin a m slot gen vt cq gq t /\
  borrowed_progress i origin a D m slot gen vt cq gq t w s u.
Proof.
  intros * Ow Names Low Higher Level Site Builder Ty Away Other Factor QA QF OK X Y Ops Current.
  pose proof (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Current)))))) as Vars.
  destruct (builder_budget _ _ _ _ _ _ _ _ Builder Vars) as (keys & Rows & Fit & _).
  assert (Listed : lookup_keys vt).
  { exists (map key_of keys). split; [rewrite Rows; apply NativeKernelLinearValues.var_rows_keys|exact Fit]. }
  assert (Good : NativeKernelLinearValues.key_fits (w,s,u)) by exact (quotient_fits _ _ _ _ OK X Y).
  destruct (test_lookup i origin plan history sigma own h F M a 0 D m slot gen vt cq gq t
    dt g A B method j arg n f tail w s u M method j (fun _ flag => TReturn flag) []
    Listed Good Current (NativeCxxLogic.fetch_here _ _ _ [] _))
    as [Early|(policy & vg & z & v & ms & full & final & res & qs & last & es & Earlier & Blocks &
       Autos & Age & Map & Found & Loc & Match & Script & Charge & Finish & Client)].
  { split; left; now apply finish_exit. }
  set (d := next (client full)).
  unfold chosen_at in Client. destruct (Nat.eqb z (List.length (rows vt))) eqn:Test.
  - destruct (index_site tail Site) as (cv & result & yes & no & rest & Tail). subst tail.
    destruct Client as (before & tau & saved & Before).
    exact (borrow_miss i origin policy before tau own saved F M (S (S d)) a D m slot gen vt cq gq t dt g
      A B method j ty q n f (SSeq (division_selection cv result yes no) rest)
      w s op x y ds limits G r St Ow Names Before Site Builder (NativeCxxLogic.fetch_here _ _ _ [] _)
      Ty Away Other Factor QA QF OK X Y Ops).
  - destruct Client as (before & tau & saved & further & Next & Before).
    assert (Le : z <= List.length (cells vt)) by (inversion Match; assumption).
    apply Nat.eqb_neq in Test. rewrite NativeUnrTableInsert.rows_cells in Test.
    destruct (NativeKernelLinearRanges.builder_fuel _ _ _ _ _ _ _ Builder) as (_ & _ & Bound).
    change (r <= 4096) in Bound.
    destruct (borrow_hit i origin policy before tau own saved k K a n L r f (enc_typed w s u) d z vg further
      D m slot gen vt cq gq t dt g A B method j Ow Names Low Higher Earlier Level ltac:(lia)
      ltac:(lia) (ex_intro _ keys Rows) Next (map_clock _ _ _ _ _ d Map) Before) as [Hit After].
    split; [exact After|]. right. right. now left.
Qed.

(* No reaching prefix, guessed index, local key, or absence of
   intervening writes is assumed. The call consumes the scope level,
   renders the singleton and follows the actual find/end result. *)
Theorem borrowed_registration : forall i origin plan history sigma own h k K M n
    a D m slot gen vt cq gq t dt g A B method j ty q w s op x y ds limits G fuel St,
  let u := Syntax.Prim op w s [x;y] in
  owed i -> covered vt t ->
  carrying i origin plan history sigma own h (borrow_call a ty q k) K M n
    a 0 D m slot gen vt cq gq t dt g A B method j ->
  NativeKernelLinear.builder_at M a ds limits G fuel St ->
  fetch M ty = Some (type_value w s) -> root ty <> a ->
  fetch M q = Some (single_factor u) -> root q <> a -> NativeCxxValue.path q <> [] ->
  Syntax.int_ty_ok w s = true -> NativeKernelTrees.term_fits x -> NativeKernelTrees.term_fits y ->
  (op = Syntax.OQuot \/ op = Syntax.ORem) ->
  follows i origin a m slot gen vt cq gq t /\
  borrowed_progress i origin a D m slot gen vt cq gq t w s u.
Proof.
  intros * Ow Names Current Builder Ty Apart Get Away Path OK X Y Ops.
  destruct (NativeKernelLinearRanges.builder_fuel _ _ _ _ _ _ _ Builder) as (Value & _ & Bound).
  pose proof (running_below _ _ _ _ _ _ _ _ (proj1 (proj2 Current))) as Low.
  assert (Earlier : a < n) by exact (NativeCxxLogic.fetch_root _ _ _ _ Value Low).
  assert (Small : (Z.of_nat fuel < 4294967296)%Z) by (change (fuel <= 4096) in Bound; lia).
  destruct (borrow_client i origin plan history sigma own h k K M n
    a D m slot gen vt cq gq t dt g A B method j ty q w s u Current Ty Get Path)
    as (rest & es & saved & Site & _ & _ & Entry).
  set (arg := borrowed ty q).
  destruct (client_scope_at i origin plan (history ++ es) sigma own saved arg rest (Caller k :: K) M n
    a 0 D m slot gen vt cq gq t dt g A B method j fuel Entry Value Small)
    as (L & fs & held & cmd & Put & _ & _ & Active & Case).
  destruct fuel as [|r].
  { destruct Case as [fail ->]. destruct Active as (Run & At & _).
    split; left; apply finish_exit; right; do 8 eexists; exact (conj Run At). }
  subst cmd.
  change (assign false M (NativeKernelLinearRanges.fuel_place a) (V_index r) = Some L) in Put.
  pose proof (proj2 (NativeKernelLinearMembers.level_assigned _ _ _ _ Put)) as Level.
  destruct (NativeKernelLinearRanges.builder_fuel_set _ _ _ _ _ _ _ r L Builder ltac:(lia) Put)
    as [After _].
  assert (LowL : NativeCxxLogic.below n L).
  { intros addr v Read. destruct (Nat.eq_dec addr a) as [->|Other]; [exact Earlier|].
    rewrite (NativeUnrBufferEvidence.assign_spares _ _ _ _ _ _ Put Other) in Read.
    exact (Low _ _ Read). }
  set (P := frame_heap a L n). set (b := S (S n)). set (f := S (S (S (S b)))).
  assert (Extend : NativeCxxLogic.extends L P).
  { unfold P,frame_at. cbn [born memory next].
    eapply NativeCxxLogic.extends_cons; [apply NativeCxxLogic.extends_refl|exact LowL|lia]. }
  assert (Keep : forall p v, root p <> a -> fetch M p = Some v -> fetch P p = Some v).
  { intros * Other Read. eapply NativeCxxLogic.fetch_extends; [|exact Extend].
    unfold fetch. now rewrite (NativeUnrBufferEvidence.assign_spares _ _ _ _ _ _ Put Other). }
  pose proof (Keep _ _ Apart Ty) as TyP. pose proof (Keep _ _ Away Get) as GetP.
  destruct (find_stmt_site _ Site) as (tail & Suffix). subst rest.
  destruct (begin_variable a arg n (SSeq find_stmt tail)) as [ret Call].
  rewrite Call in Active.
  assert (Free : NativeUnrBufferHost.whole own q = false).
  { unfold NativeUnrBufferHost.whole. destruct (NativeCxxValue.path q); [contradiction|apply andb_false_r]. }
  assert (Fit : NativeKernelTrees.term_fits u) by exact (proj2 (quotient_fits _ _ _ _ OK X Y)).
  set (F := short_stack n (Caller k :: K)).
  destruct (rendered_at i origin plan ((history ++ es) ++ fs) sigma own held ret F P b ty q w s op x y
    a 0 D m slot gen vt cq gq t dt g A B method j Active TyP GetP Free (NativeKernelTrees.tree_copies _ Fit))
    as [Early|(pre & events & paid & _ & _ & _ & Through & At & Link & Count & Live)].
  { split; left; now apply finish_exit. }
  destruct (resolve_key a arg n tail w s u f ret Call) as [search Resume].
  pose proof (found_with _ _ _ _ _ _ _ _ _ _ Call Resume) as Search. subst search.
  set (after := found_after a arg n tail w s u f).
  destruct (install_key a ty w s u P f ret after F Resume TyP i sigma own paid At)
    as (more & final & _ & _ & Steps & Seen).
  set (kv := enc_typed w s u). set (N := (f,Cell 0 kv) :: P).
  pose proof (running_below _ _ _ _ _ _ _ _ At) as Below.
  assert (Fresh : NativeCxxLogic.extends P N).
  { unfold N. eapply NativeCxxLogic.extends_cons; [apply NativeCxxLogic.extends_refl|exact Below|apply le_n]. }
  assert (Still : NativeKernelLinear.builder_at N a ds limits G r St).
  { eapply NativeKernelLinearConstraints.builder_at_extends; [exact After|].
    eapply NativeCxxLogic.extends_trans; eassumption. }
  set (past := ((history ++ es) ++ fs) ++ pre).
  eapply (borrow_lookup i origin plan (past ++ more) sigma own final k K a n L r f ty q tail
    w s op x y ds limits G St D m slot gen vt cq gq t dt g A B method j Ow Names Earlier
    ltac:(unfold f,b; lia) Level Site Still (NativeCxxLogic.fetch_extends _ _ _ _ TyP Fresh) Apart
    (Nat.lt_neq _ _ (NativeCxxLogic.fetch_root _ _ _ _ TyP Below))
    (NativeCxxLogic.fetch_extends _ _ _ _ GetP Fresh) Away
    (Nat.lt_neq _ _ (NativeCxxLogic.fetch_root _ _ _ _ GetP Below)) OK X Y Ops).
  refine (fresh_client i origin plan past sigma own paid F P f (ret (RVal (enc_of_term u)))
    a 0 D m slot gen vt cq gq t dt g A B method j more sigma final (find_call a f after)
    (Automatic f :: F) f kv At Link Count Live (le_n _) _ Seen).
  apply keep_course; [|intros [Bad|Bad]; discriminate].
  eapply course_app; [exact (proj1 Through)|exact (Steps _)].
Qed.
