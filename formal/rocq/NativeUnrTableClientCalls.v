(* Run the existing stack traversal on the isolated callee. Suspending it
   under the caller leaves the bound on the prefix at the return point,
   including when the function unwinds. *)
From Stdlib Require Import List String Bool ZArith Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeCxxSemantics NativeKernelProgram NativeKernelPublicStack NativeKernelOpenCaller NativeKernelSourceDispatch NativeUnrTarget
  NativeUnrMachine NativeUnrMarks NativeUnrHost NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrAdaptive NativeUnrScope
  NativeUnrBufferJoin NativeUnrBufferEndpoint NativeUnrBufferStack NativeUnrBufferInput
  NativeUnrBufferPrograms NativeUnrBufferTableScope NativeUnrBufferBindings NativeUnrBufferExpressions
  NativeUnrBufferStatements NativeUnrBufferClosures NativeUnrKernelMembers NativeUnrTablePickedDivisions
  NativeUnrTablePickedHost NativeUnrTableClientPath NativeUnrTableClientRoute
  NativeUnrBufferMachine NativeUnrTableBirth NativeUnrTableSearch NativeUnrTableRegistrationHost
  NativeUnrBufferDispatch NativeUnrBufferOperands NativeUnrBufferDecl NativeUnrBufferControl.
From CppL Require NativeUnrRun NativeUnrSource NativeUnrCalls NativeUnrTableStack NativeUnrOpaque
  NativeCxxLogic NativeKernelReachedTokens NativeUnrBufferSource NativeUnrBufferHost
  NativeUnrRunWithin.
Import ListNotations.
Local Open Scope list_scope.
Local Abbreviation marks := NativeUnrRun.kernel_marks.

Local Open Scope nat_scope.
Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation enter := (NativeUnrHost.entered captured).
Local Abbreviation open := (NativeUnrHost.opened captured).
Local Abbreviation route := (@in_frames unobserved ClientRegion).
Local Abbreviation plain := (@scoped ClientRegion unobserved).
Local Abbreviation source i := (course drawing reply event count (stepping i) (reply_at (actual i))).
Module Text := NativeUnrSource.

Lemma helper_entry : forall j args K, client_number j = true ->
  (mark_at marks j = None /\ table_at marks j = None) /\
  plain K closed (enter j args).
Proof.
  intros * Client. pose proof Client as Select. unfold client_number in Select.
  destruct (mark_at _ _) eqn:Un; [discriminate|].
  destruct (table_at _ _) eqn:Free; [discriminate|].
  destruct (kernel_function j) as [f|] eqn:Found; [|discriminate].
  split; [now split|]. apply andb_prop in Select as [_ Scope].
  pose proof (proj2 (NativeUnrRun.kernel_function_entry _ _ 0 Found)) as Entry.
  cbn [variant] in Entry. rewrite NativeUnrCalls.same_entered.
  unfold NativeUnrRun.kernel_enter, Text.function_body, Text.function_program.
  rewrite Un,Free,Entry. cbn [fst snd]. rewrite Found.
  apply (@function_scope ClientRegion unobserved); [intros _; reflexivity| |intro; exact I].
  apply (@pieces_from_body ClientRegion unobserved j f Found); [intros _; exact Scope|].
  intros code. apply (@body_in_scope ClientRegion unobserved _ _ _ Found Client).
Qed.

Lemma local_invoke : forall j args k K s,
  route (Running (Invoke j args k) K s) -> client_number j = true.
Proof. intros * (G & _ & fresh & (_ & _ & [Client _]) & _). exact Client. Qed.

Lemma helper_body : forall x, route x -> @scoped_body ClientRegion unobserved x.
Proof.
  intros [c K s| |] Frames; try exact I. destruct c; try exact I.
  - exact (proj2 (helper_entry _ _ _ (local_invoke _ _ _ _ _ Frames))).
  - destruct f as [self sc kind ps body env].
    destruct Frames as (G & _ & fresh & [A _] & _).
    inversion A as [self' sc' kind' ps' body' env' Test Links Scope]; subst.
    change (unmarked_locals body && @instructions ClientRegion unobserved body = true) in Test.
    apply andb_prop in Test as [Plain Pass].
    apply (@lambda_scope ClientRegion unobserved).
    + exact (closure_program ClientRegion sc body Scope Plain Pass).
    + intros _. exact A.
    + intro. exact I.
Qed.

Lemma helper_start : forall M n c, NativeCxxLogic.below n M ->
  plain [] closed c -> route (Running c [] (State M n)).
Proof.
  intros * Low Code. exists (NativeUnrOpaque.Ghost n [] []).
  apply (@running_closed ClientRegion unobserved); [|exact Code].
  split; [exact I|]. split; [exists (map fst M); reflexivity|]. split.
  - intros a InA. destruct (NativeKernelReachedTokens.root_lookup a _ InA) as [cl L].
    exact (Low a cl L).
  - intros a [].
Qed.

Lemma local_step : forall i d e y n,
  on drawing reply event count (stepping i) (reply_at (actual i)) d = Some (e,y) ->
  local_call (snd d) -> before_return i y n -> before_return i d (S n).
Proof.
  intros * Step Local Tail pre w Prefix Short.
  inversion Prefix as [|? h a fs ? One More]; subst; [exact Local|].
  rewrite Step in One. injection One as <- <-.
  apply (Tail _ _ More). exact (proj2 (Nat.succ_lt_mono _ _) Short).
Qed.

Lemma body_without_members : forall i d fs z, source i d fs z ->
  route (snd d) -> forall k K, before_return i (under_caller k K d) (List.length fs).
Proof.
  intros * Steps. induction Steps as [d|[sigma x] e w fs z One Rest IH]; intros Frames k K.
  - intros pre y Pre Le. inversion Le.
  - unfold stepping in One. rewrite pace_on in One. cbn [fst snd] in One.
    destruct (NativeUnrMachine.step _ _ _ _ x) as [[ev y]|] eqn:Step; [|discriminate One].
    injection One as -> <-.
    eapply (local_step i _ e (under_caller k K (rest_of x sigma,y))).
    + unfold stepping. rewrite pace_on. cbn [under_caller fst snd].
      rewrite (NativeUnrTableStack.suspended_step _ _ _ k K _ _ _ _ Step).
      destruct x; [reflexivity|reflexivity|discriminate Step].
    + destruct x as [c stack s| |]; [|exact I|discriminate Step]. destruct c; try exact I.
      exact (proj1 (helper_entry _ args [] (local_invoke _ _ _ _ _ Frames))).
    + apply IH. cbn [snd].
      exact (@in_frames_step unobserved ClientRegion _ _ _ _ _ Frames (helper_body x Frames) Step).
Qed.

Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation host_walk := (walk NativeUnrBufferEndpoint.point event NativeUnrBufferEndpoint.stepP).
Local Abbreviation shown i sigma own h cmd K s :=
  (client_at i (at_host i sigma own h cmd K) (sigma,Running cmd K s)).
Local Abbreviation client_view := (view NativeUnrBufferSource.kernel_anatomy).

Lemma project_local : forall i pi sigma own entry j args k K M n P a cls fields N d r,
  let c := Invoke j args k in let start := (sigma,Running c K (State M n)) in
  shown i sigma own entry c K (State M n) ->
  fetch M (at_cell a) = Some (VObj cls fields) ->
  (exists cl, N = update a cl M) -> n <= d ->
  (mark_at marks j = None /\ table_at marks j = None) ->
  plain [] closed (enter j args) ->
  reports (replying (environment i) pi) (Invoke j args) (State M n) P (State N d) r ->
  exists es tau cl,
    let target := (tau, ends k K (State N d) r) in
    let h := replaced a cl d entry in
    P (requests es) /\ through_call i start pi es target /\
    client_at i (response_point (actual i) tau own h k K r 0) target /\
    (owed i -> fit (environment i) -> pi = reply_at (actual i) ->
      host_walk (at_host i sigma own entry c K) es (response_point (actual i) tau own h k K r 0)).
Proof.
  intros * Client Read Update Time Unmarked Code Run.
  destruct (project_body i pi sigma own entry j args k K M n P a cls fields N d r
    Client Read Update Time Run) as (es & tau & cl & Paid & Path & Back & fs & -> & Body).
  exists (Action Control :: fs),tau,cl. split; [exact Paid|]. split; [exact Path|].
  split; [exact Back|]. intros Owed Fit ->.
  assert (Safe : before_return i start (S (List.length fs))).
  { refine (local_step i start (Action Control)
      (under_caller k K (sigma,Running (NativeUnrRun.kernel_enter j args) [] (State M n)))
      _ _ Unmarked _).
    - unfold stepping. rewrite pace_on, NativeUnrCalls.same_entered, NativeUnrCalls.same_opened.
      reflexivity.
    - eapply body_without_members; [exact Body|]. rewrite NativeUnrCalls.same_entered in Code.
      apply helper_start; [exact (running_below _ _ _ _ _ _ _ _ Client)|exact Code]. }
  destruct (client_route _ _ _ _ (proj1 Path) Owed Fit Safe
    ltac:(destruct r; exact I) own entry Client) as (h' & Moves & Keep & Seen).
  assert (Free : own a = false).
  { destruct (entering _ _ _ _ _ _ _ _ _ _ Client) as (_ & _ & Tags & _).
    pose proof (reads_value _ _ _ _ Tags Read ltac:(intros; discriminate)) as Plain.
    change (own a && true = false) in Plain. now rewrite andb_true_r in Plain. }
  assert (Hidden : concealed own (memory (client (replaced a cl d entry))) =
    concealed own (memory (client entry))) by (apply concealed_write; exact Free).
  assert (Kept : keeps_hidden own entry (replaced a cl d entry)).
  { repeat split. exists []. now rewrite Hidden. }
  assert (h' = replaced a cl d entry).
  { refine (same_client _ _ _ _ Keep Kept Hidden _).
    destruct Seen as [[_ Seen] _], Back as [[_ Back] _].
    transitivity (State N d).
    - destruct r; cbn [ends replay fst snd] in Seen; inversion Seen; reflexivity.
    - destruct r; cbn [ends response_point fst snd] in Back; inversion Back; reflexivity. }
  subst h'. destruct r; exact Moves.
Qed.

Theorem project_client : forall i pi sigma own entry j args k K M n P a cls fields N d r,
  let c := Invoke j args k in let start := (sigma,Running c K (State M n)) in
  shown i sigma own entry c K (State M n) ->
  fetch M (at_cell a) = Some (VObj cls fields) ->
  (exists cl, N = update a cl M) -> n <= d ->
  client_number j = true ->
  reports (replying (environment i) pi) (Invoke j args) (State M n) P (State N d) r ->
  exists es tau cl,
    let target := (tau, ends k K (State N d) r) in
    let h := replaced a cl d entry in
    P (requests es) /\ through_call i start pi es target /\
    client_at i (response_point (actual i) tau own h k K r 0) target /\
    (owed i -> fit (environment i) -> pi = reply_at (actual i) ->
      host_walk (at_host i sigma own entry c K) es (response_point (actual i) tau own h k K r 0)).
Proof.
  intros * Client Read Update Time Number Run.
  destruct (helper_entry _ args [] Number) as [Unmarked Code].
  exact (project_local i pi sigma own entry j args k K M n P a cls fields N d r
    Client Read Update Time Unmarked Code Run).
Qed.

(* This method uses the Builder scope, which also names tables in other
   methods. Check its actual body before entering normalize. *)
Lemma normal_entry : forall a term, plain [] closed (enter 438 [RLoc (at_cell a);RLoc term]).
Proof.
  intros a term. rewrite NativeUnrCalls.same_entered.
  let decl := eval vm_compute in (kernel_function 438) in
  let code := match decl with Some ?f => f end in
  assert (Decl : kernel_function 438 = Some code) by (vm_compute; reflexivity);
  pose proof (NativeUnrRunWithin.entered_function 438 code 0%N [RLoc (at_cell a);RLoc term] Decl) as Entry;
  cbn [variant] in Entry;
  rewrite Entry; clear Entry Decl.
  apply (@function_scope ClientRegion unobserved); [intros _; reflexivity| |intro; exact I].
  split; [intros e [H|[]]; discriminate H|]. split; [|discriminate 1].
  intros kind env Names. cbn [Text.exec_stmt]. apply then_scope; [|apply done_scope].
  apply bind_scope; [|apply finish_scope].
  cbn [Text.eval]. apply units_scope.
  - exact I.
  - apply roles_scope. repeat constructor; apply variable_scope.
  - intros rs. apply ordinary_call. apply variant_number; [|vm_compute; reflexivity].
    intros _. unfold Text.handed.
    assert (No : spans_of marks 334 = []) by (vm_compute; reflexivity).
    rewrite No. destruct (filter _ _); reflexivity.
Qed.
