(* The premises of adaptive_uninterrupted are met at a call site. In the run of
   check of NativeKernelGrantedCheck, at its call of check_under, the platform
   meagre, which has storage for the operations of that run alone, grants what
   the replay of the call asks for, in whatever order its seven operands are
   taken. *)
From Stdlib Require Import List String ZArith Bool Arith Lia.
From CppL Require Import NativeUnrTarget Syntax NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeCxxOperands NativeCxxLogic NativeCxxSemantics NativeCxxPermutations NativeCxxOrder NativeKernelObjects NativeKernelEncoding
  NativeKernelProgram KernelEntry NativeObligations.
From CppL Require Import NativeUnrMachine NativeUnrRealize NativeUnrProgram NativeUnrRun NativeKernelRunRequests NativeKernelPolicyRequests
  NativeKernelSiteRequests NativeKernelGrantedCheck.
From CppL Require Import NativeKernelSubscriptAllocation NativeKernelEntryOrder NativeKernelCallSites NativeKernelGuardOrder
  NativeKernelFloatFactoryResults NativeKernelDirectReplay NativeKernelDirectDepths NativeKernelFiniteReplay NativeKernelOperandChoice
  NativeKernelAdaptiveOrder NativeKernelOrderCompiler NativeKernelOrderTrace NativeKernelAdaptiveDepths NativeKernelAdaptiveSites.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Definition no_function : func := Func "" "" false "" false false false [] [] [] (TyName "" []) [] None.
Definition function_at (i : positive) : func := match kernel_function i with Some f => f | None => no_function end.
Lemma found_member : forall i (f : func) l, table_lookup i l = Some f -> In (i, f) l.
Proof.
  intros i f l. induction l as [|[j g] l IH]; cbn [table_lookup]; intros F; [discriminate F|].
  destruct (Pos.eqb_spec i j) as [<-|_]; [injection F as ->; left; reflexivity | right; exact (IH F)].
Qed.

Definition checker : func := function_at entry_point.
Definition under_arguments : list expr :=
  [EId "context" []; EId "locals" []; EId "assumptions" []; EId "proposition" []; EId "proof" []; EId "limits" []; EInt 0 SufNone].
Definition under : positive := Eval vm_compute in
  match guards checker with [_; (i, _)] => i | _ => 1%positive end.
Lemma checker_found : table_lookup entry_point kernel_functions = Some checker.
Proof. vm_cast_no_check (eq_refl (Some checker)). Qed.
Lemma checker_member : In (entry_point, checker) kernel_functions.
Proof. exact (found_member _ _ _ checker_found). Qed.

(* The first configuration of a run, with the first pick everywhere, that stop
   holds of; it need not be past x. *)
Fixpoint onward (E : platform) (stop : config -> bool) (n : nat) (x : config) : option config :=
  match n with
  | O => None
  | S n => if stop x then Some x
           else match step E kernel_enter kernel_open 0 x with Some (_, y) => onward E stop n y | None => None end
  end.
Lemma onward_runs : forall E stop n x y, onward E stop n x = Some y -> stop y = true /\ exists es, runs E kernel_enter kernel_open x es y.
Proof.
  intros E stop n. induction n as [|n IH]; intros x y H; [discriminate H|]. cbn [onward] in H. destruct (stop x) eqn:At.
  - injection H as <-. split; [exact At|]. exists []. constructor.
  - destruct (step E kernel_enter kernel_open 0 x) as [[e z]|] eqn:Move; [|discriminate H].
    destruct (IH z y H) as [Stop [es Run]]. split; [exact Stop|]. exists (e :: es). exact (Next E kernel_enter kernel_open 0 x e z es y Move Run).
Qed.
(* It is at a call of the function i; the arguments and the store of a call. *)
Definition calls (i : positive) (x : config) : bool := match x with Running (Invoke j _ _) _ _ => Pos.eqb j i | _ => false end.
Definition called (x : option config) : option (list rv * state) :=
  match x with Some (Running (Invoke _ args _) _ s) => Some (args, s) | _ => None end.
Lemma called_runs : forall E i n x args s, called (onward E (calls i) n x) = Some (args, s) ->
  exists es k K, runs E kernel_enter kernel_open x es (Running (Invoke i args k) K s).
Proof.
  intros E i n x args s H. destruct (onward E (calls i) n x) as [y|] eqn:At; [|discriminate H].
  destruct (onward_runs E (calls i) n x y At) as [Stop [es Run]]. destruct y as [c K t|e K t|o]; try discriminate H.
  destruct c; try discriminate H. cbn [calls] in Stop. apply Pos.eqb_eq in Stop. subst. injection H as -> ->. exists es. eexists _, K. exact Run.
Qed.
Definition at_call : option (list rv * state) :=
  Eval vm_compute in called (onward meagre (calls under) 4000 (Running (check_text Return) [] caller)).
Definition site_values : list rv := match at_call with Some (args, _) => args | None => [] end.
Definition site_store : state := match at_call with Some (_, s) => s | None => caller end.
Lemma at_call_is : called (onward meagre (calls under) 4000 (Running (check_text Return) [] caller)) = Some (site_values, site_store).
Proof. vm_cast_no_check (eq_refl (Some (site_values, site_store))). Qed.
Theorem site_reached : exists es k K,
  runs meagre kernel_enter kernel_open (Running (check_text Return) [] caller) es (Running (Invoke under site_values k) K site_store).
Proof. exact (called_runs meagre under 4000 _ _ _ at_call_is). Qed.

(* The names of the body of check at that call, its four parameters and the two
   buffers it has built, at the places that the run passes on. *)
Definition buffer_of (x : string) : rty :=
  match resolved kernel_names (scope_of checker) (TyName "FrameBuffer" [TyName x []]) with Some t => t | None => RAny end.
Definition class_of (x : string) : rty := match resolved kernel_names (scope_of checker) (TyName x []) with Some t => t | None => RAny end.
Definition passed (n : nat) : place := match nth_error site_values n with Some (RLoc p) => p | _ => at_cell 0 end.
Definition site_names : environment :=
  [("assumptions", BObj (buffer_of "Assumption") (passed 2)); ("locals", BObj (buffer_of "Type") (passed 1));
   ("limits", BRef (class_of "CoreLimits") (passed 5)); ("proof", BRef (class_of "ProofTerm") (passed 4));
   ("proposition", BRef (class_of "Proposition") (passed 3)); ("context", BRef (class_of "Context") (passed 0))].
Definition site_links : links :=
  [("assumptions", LObj (buffer_of "Assumption") (passed 2)); ("locals", LObj (buffer_of "Type") (passed 1));
   ("limits", LRef (class_of "CoreLimits") (passed 5)); ("proof", LRef (class_of "ProofTerm") (passed 4));
   ("proposition", LRef (class_of "Proposition") (passed 3)); ("context", LRef (class_of "Context") (passed 0))].
Lemma site_linked : forall E, text_names E site_names site_links.
Proof. intros E near. repeat (constructor; [split; [reflexivity | split; reflexivity]|]). constructor. Qed.
Lemma site_valid : forall E, valid_environment E site_names.
Proof. intros E. unfold site_names. repeat first [apply valid_object | apply valid_reference]. apply empty_environment_valid. Qed.

Lemma keys_below : forall n (M : heap), forallb (fun c => Nat.ltb (fst c) n) M = true -> below n M.
Proof.
  intros n M. induction M as [|[a c] M IH]; cbn [forallb fst]; intros H b d L; [discriminate L|]. apply andb_prop in H as [A H].
  cbn [lookup] in L. destruct (Nat.eqb_spec b a) as [->|_]; [apply Nat.ltb_lt, A | exact (IH H b d L)].
Qed.
Lemma site_store_below : forallb (fun c => Nat.ltb (fst c) (next site_store)) (memory site_store) = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma site_below : below (next site_store) (memory site_store).
Proof. exact (keys_below _ _ site_store_below). Qed.

(* The call is one of those whose arguments only read, the first class of
   recorded_site. *)
Lemma under_proved : In (under, under_arguments) (proved_calls checker).
Proof. vm_compute. repeat (first [left; reflexivity | right]). Qed.
Lemma site_early : In (under, under_arguments) (NativeKernelConditionalReturn.covered_body entry_point checker) /\
  NativeKernelConditionalReturn.site_ready entry_point checker (under, under_arguments) site_names site_store.
Proof. split; [apply in_or_app; left; exact under_proved | left; exact under_proved]. Qed.
Lemma site_recorded : recorded_site entry_point checker under under_arguments site_names site_store.
Proof. do 18 left. exact site_early. Qed.

(* An operand that is a name or a literal gives its value without a step, so in
   every order the text of the replay is the call on the seven values. *)
Definition gives (p : L.prog rv) (r : rv) : Prop := forall k : rv -> command, p k = k r.
Lemma take_given : forall i p ps r rs, gives p r -> Forall2 gives ps rs ->
  let '(ls, q, rest) := take_text i p ps in exists before x after, r :: rs = before ++ x :: after /\
    Forall2 gives ls before /\ gives q x /\ Forall2 gives rest after.
Proof.
  intros i. induction i as [|i IH]; intros p ps r rs H F; [cbn; exists [], r, rs; repeat split; [constructor | exact H | exact F]|].
  destruct F as [|q s ps rs Hq F]; [cbn; exists [], r, []; repeat split; [constructor | exact H | constructor]|]. cbn [take_text].
  specialize (IH q ps s rs Hq F). destruct (take_text i q ps) as [[ls q'] rest].
  destruct IH as (before & x & after & E & Hb & Hx & Ha). exists (r :: before), x, after. rewrite E.
  repeat split; [constructor; assumption | exact Hx | exact Ha].
Qed.
Lemma one_by_one_given : forall ps rs, Forall2 gives ps rs -> forall body c, one_by_one ps body c = body rs c.
Proof.
  intros ps rs F. induction F as [|p r ps rs H F IH]; intros body c; [reflexivity|]. cbn [one_by_one]. unfold L.sequel. rewrite H. exact (IH _ c).
Qed.
Lemma put_back : forall (before : list rv) x after, put_result (List.length before) x (before ++ after) = before ++ x :: after.
Proof.
  intros before x after. unfold put_result. rewrite firstn_app, firstn_all, skipn_app, skipn_all, Nat.sub_diag. cbn [firstn skipn].
  rewrite app_nil_r. reflexivity.
Qed.
Lemma planned_given : forall plan ps rs, Forall2 gives ps rs -> forall body c, planned plan ps body c = body rs c.
Proof.
  intros plan. induction plan as [|i plan IH]; intros ps rs F body c; [exact (one_by_one_given ps rs F body c)|].
  destruct F as [|p r ps rs H F]; [reflexivity|]. cbn [planned]. pose proof (take_given i p ps r rs H F) as T.
  destruct (take_text i p ps) as [[ls q] rest]. destruct T as (before & x & after & -> & Hb & Hx & Ha). unfold L.sequel. rewrite Hx.
  rewrite (IH (ls ++ rest) (before ++ after) (Forall2_app Hb Ha)). rewrite (Forall2_length Hb), put_back. reflexivity.
Qed.
Lemma site_given : Forall2 gives (site_texts checker site_links under_arguments) site_values.
Proof. repeat (constructor; [intros k; reflexivity|]). constructor. Qed.

Definition site_text : L.prog rv := site_call checker site_links under under_arguments site_values.
Definition site_asks : list nat := Eval vm_compute in asking meagre 4000 (Running (site_text Return) [] site_store).
Lemma site_counted : counted meagre 4000 0 (Running (site_text Return) [] site_store) = Some (List.length site_asks).
Proof. vm_cast_no_check (eq_refl (Some (List.length site_asks))). Qed.
(* The call does ask. *)
Lemma site_asks_some : site_asks <> [].
Proof. discriminate. Qed.
Lemma site_starts : NativeCxxOrderBridge.started (entry_roles meagre (kernel meagre) checker site_names under_arguments) site_store = site_store.
Proof. vm_cast_no_check (eq_refl site_store). Qed.
Theorem site_granted : forall pick, grants_replay meagre checker site_names site_links under under_arguments pick site_store.
Proof.
  intros pick d o _. rewrite site_starts. destruct (counted_grants meagre site_text _ _ _ site_counted) as [sigma Grant]. exists sigma.
  intros op part ds Ask. apply (Grant op part ds). unfold asks_for in *. rewrite (planned_given _ _ _ site_given) in Ask. exact Ask.
Qed.

Definition site_end : option (outcome state rv) := Eval vm_compute in row_source meagre checker site_names under under_arguments 40 site_store.
Lemma site_end_is : row_source meagre checker site_names under under_arguments 40 site_store = site_end.
Proof. vm_cast_no_check (eq_refl site_end). Qed.
Lemma site_end_returned : exists t r, site_end = Some (Returned t r).
Proof.
  pose proof (eq_refl : match site_end with Some (Returned _ _) => true | _ => false end = true) as Says.
  destruct site_end as [[t r|t e| |]|]; try discriminate Says. exists t, r. reflexivity.
Qed.
(* adaptive_uninterrupted speaks of this site: whatever the policy, the replay
   returns what the call returns. *)
Theorem site_replays : exists t r, row_source meagre checker site_names under under_arguments 40 site_store = Some (Returned t r) /\
  exists bound, forall pick, exists u, memory u = memory t /\
    forall j, bound <= j -> adaptive_call meagre checker site_names under under_arguments pick j site_store = Some (Returned u r).
Proof.
  destruct site_end_returned as (t & r & End). exists t, r. pose proof (eq_trans site_end_is End) as Run. split; [exact Run|].
  assert (Raw : raw_row_source meagre checker site_names under under_arguments 40 site_store = Some (Returned t r)).
  { rewrite <- End. vm_compute. reflexivity. }
  destruct (adaptive_uninterrupted entry_point checker under under_arguments meagre site_names (memory site_store) (next site_store) 40 t r
    checker_member site_below site_recorded (site_valid meagre) Raw (only_at_names_no_trial _) site_links (site_linked meagre)) as [bound All].
  exists bound. intros pick. exact (All pick (site_granted pick)).
Qed.
