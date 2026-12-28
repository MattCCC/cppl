(* A missed quotient lookup enters registration at the smaller recursion depth. *)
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
  NativeUnrBufferEndpoint NativeUnrBufferHost NativeUnrBufferEvidence NativeKernelLinearRanges
  NativeUnrBufferJoin NativeUnrBufferSteps NativeUnrBufferSource NativeUnrBufferClient
  NativeCxxOperands NativeUnrMarks NativeUnrRun NativeUnrRunWithin NativeUnrSource NativeUnrTableDispatch
  NativeUnrTableInsert NativeUnrTableStack NativeUnrTableStable NativeKernelLinearValues NativeUnrOpaque
  NativeCxxInteger NativeCxxMaps NativeUnrTableBound.
From CppL Require Import NativeUnrTablePathStep NativeUnrTablePathRecurse NativeUnrTablePathFind.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation host_walk := (walk NativeUnrBufferEndpoint.point event NativeUnrBufferEndpoint.stepP).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Abbreviation fuel_place a := (NativeCxxValue.member (at_cell a) F_fuel_).

Definition full_message := "the arithmetic system has more representable variables than the core allows".
Definition variable_size :=
  ECall (EMember (EMember (EId "system_" []) "variables") "size") [].
Definition index_check :=
  SIf false SSkip
    (CExpr (EBin BGt variable_size
      (ECall (EId "std::numeric_limits::max" [TyName "std::uint32_t" []]) [])))
    (SBlock (SReturn (Some (ECall (EFunction 426) [EStr full_message])))) SSkip.
Definition new_index := SDecl (TyConst TyAuto) "index"
  (IEq (ECast (TyName "std::uint32_t" []) variable_size)).
Definition index_code tail :=
  SSeq index_check (SSeq new_index (SSeq (SExpr registration_expr)
    (SSeq term_local (SSeq record_variable (coefficient tail))))).

Lemma index_site : forall tail,
  kernel_function 443 = Some (variable_method (SSeq find_stmt tail)) ->
  exists conversion result yes no rest,
    tail = index_code (SSeq (division_selection conversion result yes no) rest).
Proof.
  intros * Site.
  assert (At : exists conversion result yes no rest, kernel_function 443 = Some (variable_method
    (SSeq find_stmt (index_code (SSeq (division_selection conversion result yes no) rest))))).
  { let decl := eval vm_compute in (kernel_function 443) in
    change (exists conversion result yes no rest, decl = Some (variable_method
      (SSeq find_stmt (index_code (SSeq (division_selection conversion result yes no) rest))))).
    do 5 eexists. reflexivity. }
  destruct At as (conv & res & y & n & rest & At). rewrite At in Site.
  injection Site as <-. do 5 eexists. reflexivity.
Qed.

Definition report_full fail :=
  Acquire [Text (String.length full_message)] (Invoke 426 [RVal (VStr full_message)] fail).

Local Ltac first_command := lazymatch goal with |- passage ?E ?cost (Running ?cmd ?K ?s) ?z =>
  let c := eval hnf in cmd in change (passage E cost (Running c K s) z)
end.

Local Ltac access_step :=
  refine (crossing _ _ (Action Access) _ _ _ _ _ _);
    [split; [reflexivity|intros; exact (conj I eq_refl)]|intros; reflexivity|].

Lemma variable_system : forall M a xs,
  fetch M (variables_at a) = Some (variables xs) ->
  exists c fields,
    fetch M (NativeCxxValue.member (at_cell a) F_system_) = Some (VObj c fields).
Proof.
  intros * Get. unfold fetch in *. change (root (variables_at a)) with a in Get.
  change (root (NativeCxxValue.member (at_cell a) F_system_)) with a.
  destruct (lookup a M) as [cl|]; [|discriminate].
  cbn [current variables_at member at_cell version NativeCxxValue.path app path_get] in *.
  destruct (step_get (PField F_system_) (contents cl)) as [v|]; [|discriminate].
  destruct v; try discriminate. do 2 eexists. reflexivity.
Qed.

Local Ltac unchanged_step :=
  refine (crossing _ _ (Action Access) _ _ _ _ _ _);
    [split; [reflexivity|intros; exact (conj I eq_refl)]
    |intros; cbn [step NativeUnrMachine.perform];
     rewrite (proj2 (NativeCxxOperands.heap_same_iff _ _) eq_refl); reflexivity|].

Definition before_index a arg n f tail :=
  run_statement variable_kind None
    [("key",LObj (RClass C_TypedTerm) (at_cell f));
     ("frame",LObj (RClass 9%positive) (at_cell (S n)));
     ("factors",LRef (RVec (RClass C_Term)) (factors_ref arg));
     ("type",LRef (RClass C_IntType) (type_ref arg)); ("this",LRef RAny (at_cell a))]
    (SSeq new_index (SSeq (SExpr registration_expr)
      (SSeq term_local (SSeq record_variable (coefficient tail)))))
    (fun _ => done CNext) (fun u => Leave (leave_scope (after_args arg) n u)).
Definition index_start a p q := before_index a (temporary p q).

(* The overflowing branch returns this same CoreError to the variable
   caller after destroying its key and running the scope destructor. *)
Definition full_exit arg n (fail : rv -> command) :=
  forall fields, fail (RVal (VUnexpected (VObj C_CoreError fields))) =
    Leave (leave_scope (after_args arg) n
      (CReturn (RVal (VExp (RInt (KU 32)) (RClass C_CoreError) false (VObj C_CoreError fields))))).

Lemma try_index_exact : forall E a arg n f tail M c K xs,
  fetch M (variables_at a) = Some (variables xs) ->
  (Z.of_nat (List.length xs) <= difference_max)%Z ->
  exists fail,
    passage E [] (Running (on_miss a arg n f (index_code tail)) K (State M c))
      (Running (if (2^32 - 1 <? Z.of_nat (List.length xs))%Z
        then report_full fail else before_index a arg n f tail) K (State M (S c))) /\
    full_exit arg n fail.
Proof.
  intros * Get Short. destruct (variable_system _ _ _ Get) as (cl & fields & Read). eexists. split.
  { unfold on_miss, run_statement.
    remember NativeUnrRun.kernel_marks as marks eqn:Marks.
    assert (Mark : NativeUnrMarks.table_here marks division_scope
      (EMember (EId "system_" []) "variables") = false)
      by (rewrite Marks; vm_compute; reflexivity).
    first_command. apply pass_order.
    intro pick. cbv beta.
      assert (Order : pick mod 2 = 0 \/ pick mod 2 = 1)
        by (pose proof (Nat.mod_upper_bound pick 2 ltac:(discriminate)); lia).
      unfold in_any_order. cbn [map List.length NativeCxxOperands.indexed NativeCxxOperands.ordered].
      destruct Order as [-> | ->]; cbn [NativeCxxOperands.taken_out];
        rewrite Nat.mod_1_r; first_command.
    all: access_step; first_command.
    2: unchanged_step; first_command; access_step; first_command.
    all: eapply pass_peek; [exact Read|reflexivity|].
    all: first_command; rewrite Mark; first_command.
    all: eapply pass_inside_load; [exact Get|reflexivity|intros; discriminate|].
    all: first_command.
    all: unchanged_step; first_command.
    1: access_step; first_command; unchanged_step; first_command.
    all: rewrite (NativeCxxInteger.convert_in_kind (KU (Z.max 64 32)) (2^32 - 1)
      ltac:(vm_compute; reflexivity)).
    all: assert (Safe : NativeCxxInteger.in_kind (KU (Z.max 64 32)) (Z.of_nat (List.length xs)) = true)
      by (change (Z.of_nat (List.length xs) <= 2^63-1)%Z in Short;
          apply andb_true_iff; split; [apply Z.leb_le|apply Z.ltb_lt; change (Z.of_nat (List.length xs) < 2 ^ 64)%Z]; lia).
    all: rewrite (NativeCxxInteger.convert_in_kind _ _ Safe).
    all: destruct (2^32 - 1 <? Z.of_nat (List.length xs))%Z; subst marks; apply resting. }
  unfold full_exit. intros. reflexivity.
Qed.

Lemma try_index : forall E a arg n f tail M c K xs,
  fetch M (variables_at a) = Some (variables xs) ->
  (Z.of_nat (List.length xs) <= difference_max)%Z ->
  exists fail,
    passage E [] (Running (on_miss a arg n f (index_code tail)) K (State M c))
      (Running (if (2^32 - 1 <? Z.of_nat (List.length xs))%Z
        then report_full fail else before_index a arg n f tail) K (State M (S c))).
Proof.
  intros * Get Short.
  destruct (try_index_exact E a arg n f tail M c K xs Get Short) as (fail & Run & _).
  now exists fail.
Qed.

Lemma start_index : forall E a p q n f tail M c K xs,
  fetch M (variables_at a) = Some (variables xs) ->
  (Z.of_nat (List.length xs) <= difference_max)%Z ->
  exists fail,
    passage E [] (Running (missing_key a p q n f (index_code tail)) K (State M c))
      (Running (if (2^32 - 1 <? Z.of_nat (List.length xs))%Z
        then report_full fail else index_start a p q n f tail) K (State M (S c))).
Proof. intros * Get Safe. exact (try_index E a (temporary p q) n f tail M c K xs Get Safe). Qed.

Definition locals_at a arg n f ix :=
  [("index",LObj (RInt (KU 32)) (at_cell ix)); ("key",LObj (RClass C_TypedTerm) (at_cell f));
   ("frame",LObj (RClass 9%positive) (at_cell (S n)));
   ("factors",LRef (RVec (RClass C_Term)) (factors_ref arg));
   ("type",LRef (RClass C_IntType) (type_ref arg)); ("this",LRef RAny (at_cell a))].
Definition captured_links a p q := locals_at a (temporary p q).
Definition index_exit finish n u := Leave (Leave (leave_scope finish n u)).
Definition post_index n u := Leave (Leave (after_frame n u)).
Definition registered_at a arg n f tail ix :=
  run_statement variable_kind None (locals_at a arg n f ix)
    (SSeq (SExpr registration_expr) (SSeq term_local (SSeq record_variable (coefficient tail))))
    (fun _ => done CNext) (index_exit (after_args arg) n).
Definition index_registered a p q := registered_at a (temporary p q).

Lemma declare_index : forall E a arg n f tail M c K xs,
  fetch M (variables_at a) = Some (variables xs) -> fits_index (List.length xs) ->
  passage E [] (Running (before_index a arg n f tail) K (State M c))
    (Running (registered_at a arg n f tail c) (Automatic c :: K)
      (born (V_index (List.length xs)) (State M c))).
Proof.
  intros * Get Fit. destruct (variable_system _ _ _ Get) as (cl & fields & Read).
  unfold before_index,registered_at,run_statement.
  remember NativeUnrRun.kernel_marks as marks eqn:Marks.
  assert (Mark : NativeUnrMarks.table_here marks division_scope
    (EMember (EId "system_" []) "variables") = false)
    by (rewrite Marks; vm_compute; reflexivity).
  first_command. eapply pass_peek; [exact Read|reflexivity|].
  first_command. rewrite Mark. first_command.
  eapply pass_inside_load; [exact Get|reflexivity|intros; discriminate|].
  first_command.
  assert (Safe : NativeCxxInteger.in_kind (KU 32) (Z.of_nat (List.length xs)) = true)
    by (apply andb_true_iff; split; [apply Z.leb_le; lia|apply Z.ltb_lt; exact Fit]).
  rewrite (NativeCxxInteger.convert_in_kind _ _ Safe). apply pass_begin.
  apply resting.
Qed.

Lemma enter_index : forall E a p q n f tail M c K xs,
  fetch M (variables_at a) = Some (variables xs) -> fits_index (List.length xs) ->
  passage E [] (Running (index_start a p q n f tail) K (State M c))
    (Running (index_registered a p q n f tail c) (Automatic c :: K)
      (born (V_index (List.length xs)) (State M c))).
Proof. intros * Get Fit. exact (declare_index E a (temporary p q) n f tail M c K xs Get Fit). Qed.

Definition after_index a p q n f tail ix :=
  run_statement variable_kind None (captured_links a p q n f ix)
    (SSeq term_local (SSeq record_variable (coefficient tail))) (fun _ => done CNext) (post_index n).

Lemma site_command : forall a p q n f tail ix,
  index_registered a p q n f tail ix =
  register_code a (at_cell ix) (at_cell f) (at_cell (S n)) (RClass 9%positive)
    (NativeCxxValue.member p F_type) (at_cell q) (fun _ => after_index a p q n f tail ix).
Proof.
  intros. unfold index_registered,after_index,register_code,run_statement.
  reflexivity.
Qed.

Definition bill a p q n f tail ix w s x y :=
  let kv := quotient w s x y in
  Acquire (term_cost kv)
    (variable_push a (variable_fields w s kv) (fun _ => after_index a p q n f tail ix)).

Lemma ready_push : forall E a p q n f tail ix M c K xs w s x y,
  fetch M (variables_at a) = Some (variables xs) ->
  fetch M (NativeCxxValue.member p F_type) = Some (type_value w s) ->
  fetch M (at_cell f) = Some (enc_typed w s (quotient w s x y)) ->
  NativeKernelTrees.term_fits (quotient w s x y) ->
  passage E [] (Running (index_registered a p q n f tail ix) K (State M c))
    (Running (bill a p q n f tail ix w s x y) K (State M c)).
Proof.
  intros * Get Ty Key Fit. destruct (variable_system _ _ _ Get) as (cl & fields & Read).
  rewrite site_command.
  first_command. eapply pass_peek; [exact Read|reflexivity|].
  first_command. eapply pass_load; [exact Ty|reflexivity|reflexivity|].
  pose proof (NativeCxxLogic.fetch_member _ _ F_term _ (enc_of_term (quotient w s x y)) Key eq_refl) as Term.
  first_command. eapply pass_load; [exact Term|reflexivity|reflexivity|].
  unfold copy at 1. rewrite (NativeKernelTrees.tree_copies _ Fit).
  apply resting.
Qed.

Lemma fresh_client : forall i origin plan history sigma own h K M c source
    a pending D m slot gen vt cq gq t dt g A B method j more tau saved cmd F addr v,
  let N := (addr,Cell 0 v) :: M in let d := S addr in
  client_at i (at_host i sigma own h source K) (sigma,Running source K (State M c)) ->
  linked (Site (divisions_field a) cq A B method j) h gq t dt g ->
  registered a t M pending -> variable_link a M D m slot gen vt ->
  c <= addr ->
  through_call i origin (table_reply i plan) (history ++ more) (tau,Running cmd F (State N d)) ->
  client_at i (at_host i tau own saved cmd F) (tau,Running cmd F (State N d)) ->
  carrying i origin plan (history ++ more) tau own saved cmd F N d
    a pending D m slot gen vt cq gq t dt g A B method j.
Proof.
  intros * At Link Count (Table & Low & Vars) Bound Path Ready.
  pose proof (running_below _ _ _ _ _ _ _ _ At) as Below.
  assert (Earlier : a < addr).
  { pose proof (NativeCxxLogic.fetch_root _ _ _ _ Vars Below) as Small.
    change (a < c) in Small. lia. }
  split; [exact Path|]. split; [exact Ready|]. split.
  - pose proof (projected_view i sigma (fun _ => source) K own h M c (Normal (RVal VUnit)) At) as View.
    assert (Tidy : NativeUnrBufferHost.tidy (actual i) own h)
      by (clear - At; destruct At as ([_ Read] & _); inversion Read; assumption).
    pose proof (linked_view _ _ _ _ _ _ _ _ _ Link Tidy View) as Map.
    eapply running_link with (c := cmd) (K := F) (M := N) (n := d);
      [exact Link|exact Ready|].
    unfold N. eapply fresh_map; [exact (Nat.lt_neq _ _ Earlier)|exact Map].
  - split; [apply registered_fresh; [exact Earlier|exact Count]|].
    split; [exact Table|]. split; [exact Low|].
    unfold N. rewrite NativeCxxLogic.fetch_there; [exact Vars|exact (Nat.lt_neq _ _ Earlier)].
Qed.

Definition full_at i origin :=
  exists plan history sigma own h K M c fail,
    let target := (sigma,Running (report_full fail) K (State M c)) in
    through_call i origin (table_reply i plan) history target /\
    client_at i (at_host i sigma own h (report_full fail) K) target.

Definition new_local (M : list (nat * cell)) ix xs :=
  (ix,Cell 0 (V_index (List.length (xs : list value)))) :: M.

(* The lookup of a borrowed monomial reaches the registration site.
   A recursive temporary additionally reads the operands for push_back. *)
Lemma index_path_exact : forall i origin plan history sigma own h K M c
    a pending D m slot gen vt cq gq t dt g A B method j arg n f tail xs charge,
  let cmd := on_miss a arg n f (index_code tail) in
  let ix := S c in let N := new_local M ix xs in let F := Automatic ix :: K in
  carrying i origin plan history sigma own h cmd K M c a pending D m slot gen vt cq gq t dt g A B method j ->
  fetch M (variables_at a) = Some (variables xs) ->
  ((forall place v, fetch M place = Some v -> fetch N place = Some v) ->
    passage (actual i) [] (Running (registered_at a arg n f tail ix) F (State N (S ix)))
      (Running charge F (State N (S ix)))) ->
  (exists es events held fail,
    let target := (sigma,Running (report_full fail) K (State M (S c))) in
    let final := at_host i sigma own held (report_full fail) K in
    requests es = [] /\ requests events = [] /\ host_walk (at_host i sigma own h cmd K) events final /\
    through_call i origin (table_reply i plan) (history ++ es) target /\ client_at i final target /\
    full_exit arg n fail) \/
  (fits_index (List.length xs) /\ fetch N (variables_at a) = Some (variables xs) /\
   exists es events saved,
     requests es = [] /\ requests events = [] /\
     host_walk (at_host i sigma own h cmd K) events (at_host i sigma own saved charge F) /\
     carrying i origin plan (history ++ es) sigma own saved charge F N (S ix)
       a pending D m slot gen vt cq gq t dt g A B method j).
Proof.
  intros * (Path & At & Link & Count & Table & Low & Vars) Get Continue.
  assert (Short : (Z.of_nat (List.length xs) <= difference_max)%Z).
  { destruct Count as (ys & Fetch & _ & Bound). rewrite Get in Fetch.
    injection Fetch as ->. exact Bound. }
  destruct (try_index_exact (actual i) a arg n f tail M c K xs Get Short) as (fail & Test & Exit).
  destruct (2^32 - 1 <? Z.of_nat (List.length xs))%Z eqn:Full.
  { left. destruct (client_progress i origin history plan sigma own h cmd K M c
      (fun _ => report_full fail) K (State M (S c)) (Normal (RVal VUnit)) [] Path At Test)
      as (es & evs & final & Free & Quiet & Walk & Through & Reached).
    exists es,evs,final,fail. split; [exact Free|]. split; [exact Quiet|].
    exact (conj Walk (conj Through (conj Reached Exit))). }
  apply Z.ltb_ge in Full.
  assert (Fits : fits_index (List.length xs)) by (unfold fits_index; lia).
  pose proof (running_below _ _ _ _ _ _ _ _ At) as Below.
  assert (Same : forall place v, fetch M place = Some v -> fetch N place = Some v).
  { intros * Read. unfold N,new_local. rewrite NativeCxxLogic.fetch_there; [exact Read|].
    pose proof (NativeCxxLogic.fetch_root _ _ _ _ Read Below). lia. }
  pose proof (Same _ _ Get) as Fresh.
  pose proof (Continue Same) as Last.
  pose proof (declare_index (actual i) a arg n f tail M ix K xs Get Fits) as Born.
  pose proof (passage_join _ _ _ _ _ _ Test (passage_join _ _ _ _ _ _ Born Last)) as Reach.
  destruct (client_progress i origin history plan sigma own h cmd K M c (fun _ => charge) F
    (State N (S ix)) (Normal (RVal VUnit)) [] Path At Reach)
    as (es & evs & final & Silent & Quiet & Walk & Through & Reached).
  right. split; [exact Fits|]. split; [exact Fresh|]. exists es,evs,final.
  split; [exact Silent|]. split; [exact Quiet|]. split; [exact Walk|].
  exact (fresh_client i origin plan history sigma own h K M c cmd
    a pending D m slot gen vt cq gq t dt g A B method j es sigma final charge F ix (V_index (List.length xs))
    At Link Count (conj Table (conj Low Vars)) (Nat.le_succ_diag_r _) Through Reached).
Qed.

Lemma index_path : forall i origin plan history sigma own h K M c
    a pending D m slot gen vt cq gq t dt g A B method j arg n f tail xs charge,
  let cmd := on_miss a arg n f (index_code tail) in
  let ix := S c in let N := new_local M ix xs in let F := Automatic ix :: K in
  carrying i origin plan history sigma own h cmd K M c a pending D m slot gen vt cq gq t dt g A B method j ->
  fetch M (variables_at a) = Some (variables xs) ->
  ((forall place v, fetch M place = Some v -> fetch N place = Some v) ->
    passage (actual i) [] (Running (registered_at a arg n f tail ix) F (State N (S ix)))
      (Running charge F (State N (S ix)))) ->
  (exists es events held fail,
    let target := (sigma,Running (report_full fail) K (State M (S c))) in
    let final := at_host i sigma own held (report_full fail) K in
    requests es = [] /\ requests events = [] /\ host_walk (at_host i sigma own h cmd K) events final /\
    through_call i origin (table_reply i plan) (history ++ es) target /\ client_at i final target) \/
  (fits_index (List.length xs) /\ fetch N (variables_at a) = Some (variables xs) /\
   exists es events saved,
     requests es = [] /\ requests events = [] /\
     host_walk (at_host i sigma own h cmd K) events (at_host i sigma own saved charge F) /\
     carrying i origin plan (history ++ es) sigma own saved charge F N (S ix)
       a pending D m slot gen vt cq gq t dt g A B method j).
Proof.
  intros * Input Read Later.
  destruct (index_path_exact i origin plan history sigma own h K M c
    a pending D m slot gen vt cq gq t dt g A B method j arg n f tail xs charge Input Read Later)
    as [(es & events & held & fail & Cost & Free & Walk & Run & Seen & _)|Proceed].
  - left. exists es,events,held,fail.
    exact (conj Cost (conj Free (conj Walk (conj Run Seen)))).
  - now right.
Qed.

Lemma index_prefix : forall i origin plan history sigma own h K M c
    a pending D m slot gen vt cq gq t dt g A B method j arg n f tail xs charge,
  let cmd := on_miss a arg n f (index_code tail) in
  let ix := S c in let N := new_local M ix xs in let F := Automatic ix :: K in
  carrying i origin plan history sigma own h cmd K M c a pending D m slot gen vt cq gq t dt g A B method j ->
  fetch M (variables_at a) = Some (variables xs) ->
  ((forall place v, fetch M place = Some v -> fetch N place = Some v) ->
    passage (actual i) [] (Running (registered_at a arg n f tail ix) F (State N (S ix)))
      (Running charge F (State N (S ix)))) ->
  full_at i origin \/
  (fits_index (List.length xs) /\ fetch N (variables_at a) = Some (variables xs) /\
   exists es events saved,
     requests es = [] /\ requests events = [] /\
     host_walk (at_host i sigma own h cmd K) events (at_host i sigma own saved charge F) /\
     carrying i origin plan (history ++ es) sigma own saved charge F N (S ix)
       a pending D m slot gen vt cq gq t dt g A B method j).
Proof.
  intros * Before Get Continue.
  destruct (index_path i origin plan history sigma own h K M c
    a pending D m slot gen vt cq gq t dt g A B method j arg n f tail xs charge Before Get Continue)
    as [(es & events & held & fail & _ & _ & _ & Run & Seen)|Normal].
  - left. exists plan,(history ++ es),sigma,own,held,K,M,(S c),fail. exact (conj Run Seen).
  - now right.
Qed.

Lemma inserted_bill : forall i origin plan history sigma own h K M c
    a pending D m slot gen vt cq gq t dt g A B method j p q n f tail w s x y xs,
  let ty := NativeCxxValue.member p F_type in let u := quotient w s x y in
  let cmd := missing_key a p q n f (index_code tail) in
  let ix := S c in let N := new_local M ix xs in let F := Automatic ix :: K in
  let charge := bill a p q n f tail ix w s x y in
  carrying i origin plan history sigma own h cmd K M c a pending D m slot gen vt cq gq t dt g A B method j ->
  fetch M (variables_at a) = Some (variables xs) -> fetch M ty = Some (type_value w s) ->
  fetch M (at_cell f) = Some (enc_typed w s u) -> NativeKernelTrees.term_fits u ->
  full_at i origin \/
  (fits_index (List.length xs) /\ fetch N (variables_at a) = Some (variables xs) /\
   exists es events saved,
     requests es = [] /\ requests events = [] /\
     host_walk (at_host i sigma own h cmd K) events (at_host i sigma own saved charge F) /\
     carrying i origin plan (history ++ es) sigma own saved charge F N (S ix)
       a pending D m slot gen vt cq gq t dt g A B method j).
Proof.
  intros * Active Get Ty Key Fit.
  eapply index_prefix; [exact Active|exact Get|].
  intros Same. apply (ready_push (actual i) a p q n f tail ix N (S ix) F xs w s x y
    (Same _ _ Get) (Same _ _ Ty) (Same _ _ Key) Fit).
Qed.

Lemma pay_index : forall i origin plan history sigma own h K M c
    a pending D m slot gen vt cq gq t dt g A B method j p q n f tail ix w s x y xs,
  let u := quotient w s x y in let fields := variable_fields w s u in
  let charge := bill a p q n f tail ix w s x y in let next := after_index a p q n f tail ix in
  let es := RequestAt c 0 (term_cost u) :: push_events a xs fields (S c) in
  carrying i origin plan history sigma own h charge K M c
    a pending D m slot gen vt cq gq t dt g A B method j ->
  fetch M (variables_at a) = Some (variables xs) ->
  client_exit i origin \/
  exists N saved g',
    assign true M (variables_at a) (appended xs fields) = Some N /\
    host_walk (at_host i sigma own h charge K) es (at_host i sigma own saved next K) /\
    carrying i origin plan (history ++ es) sigma own saved next K N (S (S c))
      a (S pending) D m slot gen vt cq gq t dt g' A B method j.
Proof.
  intros * (Path & At & Link & Count & Table & Low & Vars) Get.
  set (k := fun _ : rv => next).
  destruct (paying_copy i sigma own h M c (term_cost u) (variable_push a fields k) K At)
    as (Ask & Step & Seen).
  unfold granted in Ask, Step, Seen.
  destruct (serve (actual i) c 0 (term_cost u)) as [err|] eqn:Serve.
  { left. left. exists plan,(history ++ [RequestAt c 0 (term_cost u)]),sigma,own,(ticked h),K,(State M (S c)),err.
    split; [|exact Seen]. apply keep_course; [|intros [Bad|Bad]; discriminate].
    eapply course_app; [exact (proj1 Path)|]. econstructor; [exact (Step _)|constructor]. }
  destruct (register_step i sigma own (ticked h) M (S c) K a fields k t pending Seen Count)
    as (ys & N & saved & Read & Walk & Run & Ready & _ & End).
  rewrite Get in Read. injection Read as <-.
  specialize (Run plan).
  destruct (granted i (S c) (variable_cost xs)) as [v|err] eqn:Pay.
  2: { left. left. exists plan,(history ++ RequestAt c 0 (term_cost u) ::
      [Action Access; RequestAt (S c) 0 (variable_cost xs)]),sigma,own,saved,K,(State N (S (S c))),err.
    split; [|exact Ready]. apply keep_course; [|intros [Bad|Bad]; discriminate].
    eapply course_app; [exact (proj1 Path)|]. econstructor; [exact (Step _)|exact (proj1 Run)]. }
  destruct End as [Append Updated].
  destruct (registration_link i sigma own h M c charge K a saved N (S (S c)) k (Normal v)
    cq A B method j gq t dt g At Ready (or_intror (ex_intro _ _ Append)) Link) as [g' Last].
  right. exists N,saved,g'. split; [exact Append|]. split.
  - econstructor; [exact Ask|exact Walk].
  - split.
    { apply keep_course; [|intros [Bad|Bad]; discriminate].
      eapply course_app; [exact (proj1 Path)|]. econstructor; [exact (Step _)|exact (proj1 Run)]. }
    split; [exact Ready|]. split; [exact Last|]. split; [exact Updated|].
    split; [exact Table|]. split; [exact Low|].
    exact (eq_trans (proj1 (registered_variables _ _ _ _ Append)) Vars).
Qed.

(* The function binds factors before type in the association list.
   Keep the actual order for the suffix. Only the newly declared term
   is needed from the environment extended by term_live. *)
Definition term_cont a p q n f tail ix (env : links) :=
  run_statement variable_kind None (firstn 1 env ++ captured_links a p q n f ix)
    (SSeq record_variable (coefficient tail)) (fun _ => done CNext).
Definition enter_term a p q n f tail ix :=
  term_live a (at_cell ix) (at_cell f) (at_cell (S n)) (RClass 9%positive)
    (NativeCxxValue.member p F_type) (at_cell q) (term_cont a p q n f tail ix) (post_index n).
Definition after_move a p q n f tail ix place :=
  run_statement variable_kind None
    (("term",LObj (RClass C_Term) place) :: captured_links a p q n f ix)
    (coefficient tail) (fun _ => done CNext) (fun u => Leave (post_index n u)).

Lemma indexed_copy : forall E a p q n f tail ix K M c w s x y,
  let u := quotient w s x y in let v := enc_of_term u in
  let k := fun _ : rv => Begin v (enter_term a p q n f tail ix) in
  let answer := match serve E c 0 (term_cost u) with
    | Some e => Thrown e | None => Normal (RVal VUnit) end in
  fetch M (at_cell f) = Some (enc_typed w s u) -> NativeKernelTrees.term_fits u ->
  passage E [(c,0,term_cost u)] (Running (after_index a p q n f tail ix) K (State M c))
    (ends k K (State M (S c)) answer).
Proof.
  intros * Get Fit.
  destruct (copying_term a (at_cell ix) (at_cell f) (at_cell (S n)) (RClass 9%positive)
    (NativeCxxValue.member p F_type) (at_cell q) variable_kind None
    (term_cont a p q n f tail ix) (post_index n) Syntax.OQuot w s x y Fit)
    as (h & Read & Copy).
  change (after_index a p q n f tail ix =
    Load (NativeCxxValue.member (at_cell f) F_term) h) in Read.
  rewrite Read. eapply pass_load;
    [exact (NativeCxxLogic.fetch_member _ _ F_term _ v Get eq_refl)|reflexivity|reflexivity|].
  unfold v,u,quotient. rewrite Copy. apply pass_acquire.
  unfold answer,u,quotient. cbn [next]. destruct (serve E c 0 _); apply resting.
Qed.

Lemma indexed_move : forall a p q n f tail ix place,
  exists k,
    enter_term a p q n f tail ix place = Arrange k /\
    forall pick, k pick = vars_call a (at_cell ix) (at_cell f) (after_move a p q n f tail ix place).
Proof.
  intros. eexists. split; [reflexivity|]. intro pick. cbv beta.
  assert (Mark : NativeUnrMarks.table_here NativeUnrRun.kernel_marks division_scope
       (EId "variables_" []) = true) by (vm_compute; reflexivity).
  rewrite Mark.
  lazymatch goal with |- context [in_any_order _ ?us _ _] =>
    let head := eval hnf in us in
    let args := lazymatch head with ?x :: ?tail =>
       let rest := eval hnf in tail in
       lazymatch rest with ?y :: ?endargs => constr:([x;y]) end end in
    change us with args
  end.
  assert (Order : pick mod 2 = 0 \/ pick mod 2 = 1)
    by (pose proof (Nat.mod_upper_bound pick 2 ltac:(discriminate)); lia).
  unfold in_any_order. cbn [map List.length NativeCxxOperands.indexed NativeCxxOperands.ordered].
  destruct Order as [-> | ->]; cbn [NativeCxxOperands.taken_out]; reflexivity.
Qed.

Lemma reach_move : forall i origin plan history sigma own h K M c
    a pending D m slot gen vt cq gq t dt g A B method j p q n f tail ix w s x y,
  let u := quotient w s x y in let cmd := after_index a p q n f tail ix in
  let d := S c in let N := (d,Cell 0 (enc_of_term u)) :: M in let F := Automatic d :: K in
  let k := after_move a p q n f tail ix (at_cell d) in
  let call := vars_call a (at_cell ix) (at_cell f) k in
  let picks z := sigma (S z) in
  carrying i origin plan history sigma own h cmd K M c a pending D m slot gen vt cq gq t dt g A B method j ->
  fetch M (at_cell f) = Some (enc_typed w s u) -> NativeKernelTrees.term_fits u ->
  client_exit i origin \/
  exists es events saved,
    requests es = [(c,0,term_cost u)] /\ requests events = [(c,0,term_cost u)] /\
    host_walk (at_host i sigma own h cmd K) events (at_host i picks own saved call F) /\
    carrying i origin plan (history ++ es) picks own saved call F N (S d)
      a pending D m slot gen vt cq gq t dt g A B method j.
Proof.
  intros * (Path & At & Link & Count & Table) Get Fit.
  pose proof (indexed_copy (actual i) a p q n f tail ix K M c w s x y Get Fit) as Pass.
  set (given := granted i c (term_cost u)).
  set (copy := fun _ : rv => Begin (enc_of_term u) (enter_term a p q n f tail ix)).
  destruct (client_progress i origin history plan sigma own h cmd K M c copy K (State M d)
    given [(c,0,term_cost u)] Path At Pass)
    as (es & evs & entry & Price & Cost & Walk & Through & Reached).
  unfold given,granted in Through,Reached,Walk.
  destruct (serve (actual i) c 0 (term_cost u)) as [err|] eqn:Serve.
  { left. eapply client_thrown; [exact Through|exact Reached]. }
  destruct (indexed_move a p q n f tail ix (at_cell d)) as (move & Head & Moved).
  assert (Opens : paired (copy (RVal VUnit)) K (State M d)
    (Arrange move) F (State N (S d))).
  { apply paired_begin. cbn [next]. rewrite Head. apply paired_rest. }
  destruct (Opens i sigma own entry Reached) as (fs & saved & Quiet & First & Begin & Mark).
  destruct (arrange_client _ _ _ _ _ _ _ Mark) as (HeadStep & Step & Seen).
  rewrite Moved in HeadStep,Step,Seen.
  right. exists (es ++ fs ++ [Action Control]),(evs ++ fs ++ [Action Control]),saved.
  split; [unfold requests in *; rewrite !flat_map_app,Price,Quiet; reflexivity|].
  split; [unfold requests in *; rewrite !flat_map_app,Cost,Quiet; reflexivity|].
  split; [eapply walks_together; [exact Walk|eapply walk_last; eassumption]|].
  refine (fresh_client i origin plan history sigma own h K M c cmd
    a pending D m slot gen vt cq gq t dt g A B method j _ picks saved call F d (enc_of_term u)
    At Link Count Table (Nat.le_succ_diag_r _) _ Seen).
  apply keep_course; [|intros [Bad|Bad]; discriminate]. rewrite app_assoc.
  eapply course_app; [exact (proj1 Through)|]. eapply course_app; [exact (Begin _)|].
  econstructor; [exact (Step _)|constructor].
Qed.

(* Each repeated registration of a variable starts at a smaller
   recursion level. This bound uses only the rows carried by the
   physical table and the number of levels still available. *)
Definition variable_budget t r :=
  exists names, rows t = map var_row names /\
    every NativeKernelLinearValues.key_fits (map key_of names) /\
    (Z.of_nat (List.length (rows t)) + Z.of_nat r <= 2^32 + 4096)%Z.

Lemma builder_budget : forall M a ds L G fuel St t,
  NativeKernelLinear.builder_at M a ds L G fuel St ->
  fetch M (vars a) = Some (map_value T_variables (rows t)) ->
  variable_budget t fuel.
Proof.
  intros * Builder Table.
  destruct (builder_variables _ _ _ _ _ _ _ _ Builder Table)
    as (xs & names & fields & _ & _ & Rows & Fit & _ & Count & Bound).
  destruct (NativeKernelLinearRanges.builder_fuel _ _ _ _ _ _ _ Builder) as (_ & _ & Small).
  exists names. split; [exact Rows|]. split; [exact Fit|].
  change (fuel <= 4096) in Small. lia.
Qed.

Lemma advance_budget : forall t w s u ix i t' r r',
  variable_budget t r -> NativeKernelLinearValues.key_fits (w,s,u) ->
  (rows t' = rows t \/ rows t' = insert_at i (enc_typed w s u,V_index ix) (rows t)) ->
  r' < r -> variable_budget t' r'.
Proof.
  intros * (names & Rows & Fit & Bound) Key [Same|More] Lower.
  - exists names. rewrite Same. split; [exact Rows|]. split; [exact Fit|lia].
  - exists (insert_at i (w,s,u,ix) names). split.
    + rewrite More, NativeCxxMaps.map_insert_at, Rows. reflexivity.
    + split.
      * rewrite NativeKernelLinearValues.insert_keys.
        exact (NativeKernelLinearValues.every_insert_at _ _ _ _ _ Fit Key).
      * rewrite More. unfold insert_at. rewrite length_app. cbn [List.length].
        rewrite firstn_length, skipn_length. lia.
Qed.

Lemma budget_depth : forall D slot gen t r,
  table_in D slot gen t -> variable_budget t r -> (depth t < 2 ^ 28)%Z.
Proof.
  intros * (_ & _ & _ & Heights & Balance) (names & _ & _ & Bound).
  assert (Len : List.length (rows t) <= 2^33).
  { apply Nat2Z.inj_le. rewrite Nat2Z.inj_pow.
    change (Z.of_nat (List.length (rows t)) <= 2^33)%Z. lia. }
  pose proof (NativeUnrTableBound.depth_bounded t 33 Heights Balance Len) as Depth.
  assert (Small : (2 * Z.of_nat (33 + 2) < 2 ^ 28)%Z) by reflexivity.
  clear - Depth Small. lia.
Qed.

(* The new entry starts at the same missed lookup. Keep the host
   walk as well as the original source prefix with its actual picks. *)
Definition entered i origin a pending D m slot gen vt cq gq tree w s x y r
    M conversion result yes no rest :=
  exists plan history sigma own h K c p q n f xs N events trace saved dt g A B method j fields,
    let tail := SSeq (division_selection conversion result yes no) rest in
    let cmd := missing_key a p q n f (index_code tail) in
    let ix := S c in let z := S ix in let d := S (S z) in let b := S d in
    let u := quotient w s x y in let v := enc_of_term u in
    let F := Automatic b :: Automatic ix :: K in let L := (b,Cell 0 v) :: N in
    let k := after_move a p q n f tail ix (at_cell b) in
    let call := vars_call a (at_cell ix) (at_cell f) k in
    let picks m := sigma (S m) in
    let ty := NativeCxxValue.member p F_type in
    let reqs := [(z,0,term_cost u); (S z,0,variable_cost xs); (d,0,term_cost u)] in
    fetch M (variables_at a) = Some (variables xs) /\ fits_index (List.length xs) /\
    assign true (new_local M ix xs) (variables_at a) (appended xs (variable_fields w s u)) = Some N /\
    requests events = reqs /\ requests trace = reqs /\
    host_walk (at_host i sigma own h cmd K) events (at_host i picks own saved call F) /\
    carrying i origin plan (history ++ trace) picks own saved call F L (S b)
      a (S pending) D m slot gen vt cq gq tree dt g A B method j /\
    fetch L (at_cell a) = Some (VObj C_Builder fields) /\
    fetch L (at_cell f) = Some (enc_typed w s u) /\
    fetch L (at_cell ix) = Some (V_index (List.length xs)) /\
    fetch L ty = Some (type_value w s) /\ root ty <> a /\ root ty <> f /\
    fetch L (at_cell q) = Some (singleton w s x y) /\ q <> a /\ q <> f /\
    fetch L (fuel_place a) = Some (enc_fuel r) /\
    (arranged a M -> arranged a L).

Definition new_entry i origin a pending D m slot gen vt cq gq tree w s x y r :=
  exists M conversion result yes no rest,
    arranged a M /\
    kernel_function 443 = Some (variable_method (SSeq find_stmt
      (index_code (SSeq (division_selection conversion result yes no) rest)))) /\
    entered i origin a pending D m slot gen vt cq gq tree w s x y r M conversion result yes no rest.

Lemma register_miss : forall i origin plan history sigma own h K M c
    a pending D m slot gen vt cq gq t dt g A B method j p q n f conversion result yes no rest w s x y r fields,
  let ty := NativeCxxValue.member p F_type in let u := quotient w s x y in
  let tail := SSeq (division_selection conversion result yes no) rest in
  let cmd := missing_key a p q n f (index_code tail) in
  carrying i origin plan history sigma own h cmd K M c a pending D m slot gen vt cq gq t dt g A B method j ->
  fetch M (at_cell a) = Some (VObj C_Builder fields) ->
  fetch M (at_cell f) = Some (enc_typed w s u) -> fetch M ty = Some (type_value w s) ->
  root ty <> a -> root ty <> f -> fetch M (at_cell q) = Some (singleton w s x y) ->
  fetch M (fuel_place a) = Some (enc_fuel r) -> NativeKernelTrees.term_fits u ->
  client_exit i origin \/ full_at i origin \/
  entered i origin a pending D m slot gen vt cq gq t w s x y r M conversion result yes no rest.
Proof.
  intros * Before Builder Key Ty Apart Other Factors Fuel Fit.
  destruct (proj1 (proj2 (proj2 (proj2 Before)))) as (xs & Get & _).
  destruct (inserted_bill i origin plan history sigma own h K M c
    a pending D m slot gen vt cq gq t dt g A B method j p q n f tail w s x y xs Before Get Ty Key Fit)
    as [Full|(Fits & Fresh & es & evs & entry & Quiet & Silent & Begin & Charged)].
  { right. now left. }
  set (ix := S c). set (z := S ix). set (d := S (S z)). set (b := S d).
  set (G := Automatic ix :: K). set (P := new_local M ix xs).
  set (payments := RequestAt z 0 (term_cost u) :: push_events a xs (variable_fields w s u) (S z)).
  destruct (pay_index i origin plan (history ++ es) sigma own entry G P z
    a pending D m slot gen vt cq gq t dt g A B method j p q n f tail ix w s x y xs Charged Fresh)
    as [Early|(N & paid & g' & Append & Walk & After)]; [now left|].
  pose proof (running_below _ _ _ _ _ _ _ _ (proj1 (proj2 Before))) as Below.
  assert (Safe : forall place v, fetch M place = Some v -> fetch P place = Some v).
  { intros * Read. unfold P,new_local. rewrite NativeCxxLogic.fetch_there; [exact Read|].
    pose proof (NativeCxxLogic.fetch_root _ _ _ _ Read Below). lia. }
  assert (Far : f <> a) by (intro Eq; rewrite Eq, Builder in Key; discriminate).
  assert (FarQ : q <> a) by (intro Eq; rewrite Eq, Builder in Factors; discriminate).
  assert (Diff : q <> f) by (intro Eq; rewrite Eq, Key in Factors; discriminate).
  destruct (registered_variables _ _ _ _ Append) as (_ & Keep).
  assert (Use : fetch N (at_cell f) = Some (enc_typed w s u))
    by exact (eq_trans (Keep (at_cell f) Far) (Safe _ _ Key)).
  destruct (reach_move i origin plan ((history ++ es) ++ payments) sigma own paid G N d
    a (S pending) D m slot gen vt cq gq t dt g' A B method j p q n f tail ix w s x y After Use Fit)
    as [Early|(fs & events & saved & Price & Cost & Run & Moved)]; [now left|].
  destruct (builder_write P N a fields (variables_at a) true _ F_system_ [PField F_variables]
    (Safe _ _ Builder) eq_refl eq_refl Append) as [new Have].
  set (L := (b,Cell 0 (enc_of_term u)) :: N).
  assert (Now : forall place v, fetch N place = Some v -> fetch L place = Some v).
  { intros * Read. unfold L. rewrite NativeCxxLogic.fetch_there; [exact Read|].
    pose proof (NativeCxxLogic.fetch_root _ _ _ _ Read
      (running_below _ _ _ _ _ _ _ _ (proj1 (proj2 After)))). unfold b,d,z,ix in *. lia. }
  assert (FreshIx : ix <> a).
  { pose proof (NativeCxxLogic.fetch_root _ _ _ _ Builder Below) as Small. change (a < c) in Small. lia. }
  right. right. exists plan,history,sigma,own,h,K,c,p,q,n,f,
    xs,N,(evs ++ payments ++ events),(es ++ payments ++ fs),saved,dt,g',A,B,method,j,new.
  split; [exact Get|]. split; [exact Fits|]. split; [exact Append|].
  split; [unfold requests in *; rewrite !flat_map_app,Silent,Cost; reflexivity|].
  split; [unfold requests in *; rewrite !flat_map_app,Quiet,Price; reflexivity|].
  split; [eapply walks_together; [exact Begin|eapply walks_together; [exact Walk|exact Run]]|].
  split; [rewrite !app_assoc; exact Moved|]. split; [exact (Now _ _ Have)|].
  split; [exact (Now _ _ Use)|]. split.
  - exact (Now _ _ (eq_trans (Keep (at_cell ix) FreshIx) (NativeCxxLogic.fetch_here ix 0 _ [] M))).
  - split; [exact (Now _ _ (eq_trans (Keep ty Apart) (Safe _ _ Ty)))|].
    split; [exact Apart|]. split; [exact Other|].
    split; [exact (Now _ _ (eq_trans (Keep (at_cell q) FarQ) (Safe _ _ Factors)))|].
    split; [exact FarQ|]. split; [exact Diff|].
    split; [exact (Now _ _ (eq_trans (fuel_sibling a (variables_at a) _ _ _ _ eq_refl eq_refl Append)
      (Safe _ _ Fuel)))|].
    intros Layout. unfold L. apply arranged_fresh.
    + pose proof (NativeCxxLogic.fetch_root _ _ _ _ Builder Below) as Small. change (a < c) in Small.
      unfold b,d,z,ix. lia.
    + apply (arranged_append _ _ _ _ Append).
      unfold P,new_local. apply arranged_fresh; [exact (not_eq_sym FreshIx)|exact Layout].
Qed.

Definition row_context a stack M read :=
  exists n key_at w s x y key k K L,
    let start := S (S n) in
    stack = Automatic key_at :: short_stack start (singleton_stack n k K) /\
    M = (key_at,Cell 0 key) :: L /\
    a < key_at /\ variable_frame a n w s x y L /\ index_result start read.

Definition variable_hit i origin a pending D m slot gen vt cq gq t :=
  exists plan history sigma own h k K M d dt g A B method j z vg,
    z < List.length (rows vt) /\
    row_context a K M k /\
    map_at T_variables (rows vt) vg (State M d) (vars a) /\
    carrying i origin plan history sigma own h (found_key d k) (Automatic d :: K)
      (holding M d z vg a) (S (S d)) a pending D m slot gen vt cq gq t dt g A B method j.

Lemma after_test : forall i origin a pending D m slot gen vt cq gq t w s x y fuel C op part resume stack,
  NativeKernelTrees.term_fits (quotient w s x y) ->
  tested i origin a pending D m slot gen vt cq gq t w s x y fuel C op part resume stack ->
  client_exit i origin \/ full_at i origin \/ variable_hit i origin a pending D m slot gen vt cq gq t \/
  exists r, Nat.pred fuel = S r /\ new_entry i origin a pending D m slot gen vt cq gq t w s x y r.
Proof.
  intros * Fit (own & k & K & M & n & p & dt & g & A & B & method & j & tail & fields & r &
    policy & vg & z & physical & ms & full & final & res & qs & last & es & Site &
    Builder & Ty & Apart & Other & Look & _ & _ & Level & Fuel & _ & _ & _ & _ & Map &
    _ & _ & Hand & _ & _ & _ & Choice & Layout & Frame).
  set (q := S n). set (start := S (S n)). set (b := S (S start)). set (f := S (S (S (S b)))).
  set (F := Automatic f :: short_stack start (singleton_stack n k K)).
  set (kv := enc_typed w s (quotient w s x y)). set (L := (f,Cell 0 kv) :: M).
  set (d := next (client full)).
  unfold chosen,chosen_at in Choice. destruct (Nat.eqb z (List.length (rows vt))) eqn:Test.
  - destruct (index_site tail Site) as (conversion & result & yes & no & rest & Tail). subst tail.
    destruct Choice as (history & sigma & h & Before).
    destruct (register_miss i origin policy history sigma own h F L (S (S d))
      a pending D m slot gen vt cq gq t dt g A B method j p q start f conversion result yes no rest w s x y r fields
      Before Builder (NativeCxxLogic.fetch_here _ _ _ [] _) Ty Apart Other
      (NativeCxxHeapLogic.fetch_cell _ _ _ _ Look) Fuel Fit) as [Early|[Full|More]].
    + now left.
    + right. now left.
    + right. right. right. exists r. split; [exact Level|].
      exists L,conversion,result,yes,no,rest. exact (conj Layout (conj Site More)).
  - destruct Choice as (history & sigma & h & further & Read & Before). right. right. left.
    exists policy,history,sigma,own,h,further,F,L,d,dt,g,A,B,method,j,z,vg.
    split.
    2: { split; [|exact (conj (map_clock _ _ _ _ _ d Map) Before)].
         exists n,f,w,s,x,y,kv,k,K,M. split; [reflexivity|]. split; [reflexivity|].
         split; [|exact (conj Frame Read)].
         destruct Frame as (old & level & Low & _). lia. }
    assert (Le : z <= List.length (cells vt)) by (inversion Hand; assumption).
    rewrite <- NativeUnrTableInsert.rows_cells in Le. apply Nat.eqb_neq in Test. lia.
Qed.

(* No caller supplies a size bound for this second emplace. Both the
   physical row witnesses and their depth follow from the first site. *)
Theorem registration_move : forall i origin pre base sigma own h M n K a idx addr frame t ty factors
    kind cur conversion result yes no rest cont ret ix w s op x y fuel
    cq A B method j gq tree dt pending C D m action part slot gen vt resume stack xs ds L G St,
  let u := Syntax.Prim op w s [x;y] in
  NativeKernelLinear.builder_at M a ds L G fuel St ->
  variable_link a M D m slot gen vt ->
  fetch M (at_cell addr) = Some (enc_typed w s u) ->
  fetch M (at_cell idx) = Some (V_index ix) -> fits_index ix ->
  Syntax.int_ty_ok w s = true -> NativeKernelTrees.term_fits x -> NativeKernelTrees.term_fits y ->
  registration_response i origin pre base sigma own h M n K a idx addr frame t ty factors
    kind cur conversion result yes no rest cont ret ix w s op x y fuel
    cq A B method j gq tree dt pending C D m action part slot gen vt resume stack xs ->
  client_exit i origin \/ full_at i origin \/
  exists D' m' vt',
    key_present (enc_typed w s u) vt' /\
    ((D' = D /\ m' = m /\ vt' = vt) \/
     exists at_ix, m' = S m /\ cells vt' = insert_at at_ix m (cells vt) /\
       rows vt' = insert_at at_ix (enc_typed w s u,V_index ix) (rows vt)) /\
    (division_hit i origin a pending D' m' slot gen vt' cq gq tree \/
     exists t' pos,
       rows t' = insert_at pos (division_row (quotient_key w s x y)) (rows tree) /\
       (variable_hit i origin a pending D' m' slot gen vt' cq gq t' \/
        exists r, Nat.pred fuel = S r /\ variable_budget vt' (S r) /\ (depth vt' < 2 ^ 28)%Z /\
          new_entry i origin a pending D' m' slot gen vt' cq gq t' w s x y r)).
Proof.
  intros * Builder Table Key Index Fit OK X Y Response.
  destruct (registration_find i origin pre base sigma own h M n K a idx addr frame t ty factors
    kind cur conversion result yes no rest cont ret ix w s op x y fuel
    cq A B method j gq tree dt pending C D m action part slot gen vt resume stack xs ds L G St
    (fun _ flag => TReturn flag) [] Builder Table Key Index Fit OK X Y Response)
    as [Early|(D' & m' & vt' & Size & _ & Change & [Hit|(t' & pos & Added & Test)])].
  { now left. }
  { right. right. exists D',m',vt'. exact (conj Size (conj Change (or_introl Hit))). }
  destruct (after_test i origin a pending D' m' slot gen vt' cq gq t' w s x y fuel C action part
    (fun _ flag => TReturn flag) []
    (proj2 (quotient_fits _ _ _ _ OK X Y)) Test) as [Early|[Full|Done]].
  { now left. }
  { right. now left. }
  right. right. exists D',m',vt'. split; [exact Size|]. split; [exact Change|].
  right. exists t',pos. split; [exact Added|].
  destruct Done as [Hit|(r & Level & Entry)]; [now left|].
  right. exists r. split; [exact Level|].
  assert (Fits : NativeKernelLinearValues.key_fits (w,s,u)).
  { pose proof (NativeKernelLinearValues.int_ty_ok_width _ _ OK) as Width.
    split; [exact Width|]. cbn [u NativeKernelTrees.term_fits every List.length].
    split; [exact Width|]. split; [vm_compute; reflexivity|exact (conj X (conj Y I))]. }
  pose proof (builder_budget _ _ _ _ _ _ _ _ Builder (proj2 (proj2 Table))) as Original.
  assert (Next : variable_budget vt' (S r)).
  { destruct Change as [(_ & _ & ->)|(idx' & _ & _ & Rows)].
    - exact (advance_budget _ _ _ _ ix 0 vt fuel (S r) Original Fits (or_introl eq_refl) ltac:(lia)).
    - exact (advance_budget _ _ _ _ ix idx' vt' fuel (S r) Original Fits (or_intror Rows) ltac:(lia)). }
  split; [exact Next|]. split; [|exact Entry].
  destruct Entry as (N & cv & out & yes' & no' & rest' & _ & _ & plan & previous & who & held &
    first & frames & c & p & q & b & f & elems & H & events & trail & saved & names &
    g & A' & B' & op' & j' & fields & _ & _ & _ & _ & _ & _ & Carried & _).
  exact (budget_depth D' slot gen vt' (S r) (proj1 (proj2 (proj2 (proj2 (proj2 Carried))))) Next).
Qed.
