(* Term::primitive in the Builder. An arbitrary argument vector has
   the same three parameter slots and the same move, whether the
   primitive denotes a conversion, a quotient or a remainder. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxSemantics
  NativeCxxValue NativeCxxPlatform NativeCxxMachine NativeKernelProgram NativeKernelObjects
  NativeKernelEncoding NativeKernelLinearState NativeKernelOrderedTable NativeKernelSourceDispatch
  NativeUnrTarget NativeUnrMachine NativeUnrLibrary NativeUnrHost NativeUnrAdaptive NativeUnrPlatforms
  NativeUnrEveryPlatform NativeUnrKernelMembers.
From CppL Require NativeCxxLogic NativeKernelTrees NativeKernelNormalizationLeaves NativeKernelLinearValues
  NativeKernelLinear NativeUnrRun NativeUnrRunWithin NativeUnrSource NativeUnrMarks.
From CppL Require Import NativeUnrBufferMachine NativeUnrTableMachine NativeUnrTableLogic
  NativeUnrTableTree NativeUnrTableStored NativeUnrTableSearch NativeUnrTableAgreement NativeUnrSpecialSource
  NativeUnrTableCompared NativeUnrTableCallbacks NativeUnrTablePickedHost NativeUnrTableProjection
  NativeUnrTablePicks NativeUnrTableBuilder NativeUnrTableBirth.
From CppL Require NativeUnrTableStable.
From CppL Require NativeUnrBufferHost NativeUnrBufferJoin NativeUnrBufferClient
  NativeUnrBufferSource NativeUnrBufferTags NativeUnrBufferEndpoint.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation image := (view NativeUnrBufferSource.kernel_anatomy).
Local Abbreviation stepP := non_table_step.
Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation source i pi := (course drawing reply event count (stepping i) pi).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation host_walk := (walk NativeUnrBufferEndpoint.point event non_table_step).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Abbreviation shown i sigma own h cmd K s :=
  (client_at i (at_host i sigma own h cmd K) (sigma,Running cmd K s)).

Definition op_value op := VEnum E_PrimOp (Z.of_nat (op_number op)).
Definition arg_value xs := VVec (RClass C_Term) (map enc_of_term xs).
Definition target_type w s := enc_int w (sign_number s).
Definition empty_args := VVec (RClass C_Term) [].
Definition primitive_args op w s xs := [RVal (op_value op);RVal (target_type w s);RVal (arg_value xs)].
Definition arg_heap M n op w s := (S n,Cell 0 (target_type w s)) :: (n,Cell 0 (op_value op)) :: M.
Definition primitive_stack n call K := Automatic (S n) :: Automatic n :: Caller call :: K.
Definition param_slot n := S (S n).
Definition return_slot n := S (param_slot n).
Definition arg_local M n op w s v := (param_slot n,Cell 0 v) :: arg_heap M n op w s.

Local Ltac head_cmd :=
  lazymatch goal with |- ?c = ?r => let cmd := eval hnf in c in change (cmd = r) end.

(* Parameter slots are installed only after successful conversion. *)
Lemma prepare : forall M n K k op w s xs,
  exists f g h j,
    paired (Invoke 235 (primitive_args op w s xs) k) K (State M n)
      (Begin (arg_value xs) f)
      (Automatic (S n) :: Automatic n :: Caller k :: K)
      (State (arg_heap M n op w s) (S (S n))) /\
    f (at_cell (S (S n))) = Load (at_cell n) g /\
    g (op_value op) = Load (at_cell (S n)) h /\
    h (target_type w s) = Load (at_cell (S (S n))) j /\
    j (arg_value xs) = Write false (at_cell (S (S n))) empty_args
      (Leave (Leave (Leave (Return (RVal (enc_of_term (Prim op w s xs))))))).
Proof.
  intros.
  let decl := eval vm_compute in (kernel_function 235) in
  let code := match decl with Some ?f => f end in
  assert (D : kernel_function 235 = Some code) by (vm_compute; reflexivity);
  pose proof (NativeUnrRunWithin.entered_function 235 code 0%N (primitive_args op w s xs) D) as Entry.
  cbn [NativeUnrMarks.variant] in Entry.
  do 4 eexists. split.
  - refine (paired_step _ _ _ (Action Control) _ _ _ _ _ _ _ _ eq_refl _);
      [split; [reflexivity|intros; split; reflexivity]|intros E0 pick; reflexivity|].
    rewrite Entry.
    do 2 (lazymatch goal with |- paired ?cmd _ _ _ _ _ =>
      let c := eval hnf in cmd in change cmd with c end; apply paired_begin).
    lazymatch goal with |- paired ?cmd _ _ _ _ _ =>
      let c := eval hnf in cmd in change cmd with c end. apply paired_rest.
  - do 3 (split; [head_cmd; reflexivity|]). head_cmd. rewrite NativeKernelTrees.enc_term_prim. reflexivity.
Qed.

Lemma begin_terms : forall f g h j M n op w s xs K,
  f (at_cell (param_slot n)) = Load (at_cell n) g ->
  g (op_value op) = Load (at_cell (S n)) h ->
  h (target_type w s) = Load (at_cell (param_slot n)) j ->
  paired (Begin (arg_value xs) f) K (State (arg_heap M n op w s) (param_slot n))
    (Load (at_cell (param_slot n)) j) (Automatic (param_slot n) :: K)
    (State (arg_local M n op w s (arg_value xs)) (return_slot n)).
Proof.
  intros * Start Op TypeAt. apply paired_begin. cbn [born next].
  rewrite Start.
  eapply paired_load with (v := op_value op).
  - cbn [born memory next]. unfold arg_heap.
    do 2 rewrite NativeCxxLogic.fetch_there by (cbn [root at_cell]; unfold param_slot; lia).
    apply NativeCxxLogic.fetch_here.
  - reflexivity.
  - intros; discriminate.
  - rewrite Op. eapply paired_load with (v := target_type w s).
    + cbn [born memory next]. rewrite NativeCxxLogic.fetch_there by (cbn [root at_cell]; unfold param_slot; lia).
      unfold arg_heap. apply NativeCxxLogic.fetch_here.
    + reflexivity.
    + intros; discriminate.
    + rewrite TypeAt. apply paired_rest.
Qed.

(* The argument vector is an ordinary local. The owner bit is read
   before its birth, so neither the load nor the move writes a buffer. *)
Lemma move_terms : forall i sigma (own : nat -> bool) h M n K a xs k last,
  let p := at_cell a in
  let c := Load p k in
  let pre := (a,Cell 0 (arg_value xs)) :: M in
  let post := (a,Cell 0 empty_args) :: M in
  let es := [Action Access; ChangeCell false p empty_args] in
  own a = false -> k (arg_value xs) = Write false p empty_args last ->
  shown i sigma own h c K (State pre n) ->
  exists h', host_walk (at_host i sigma own h c K) es (at_host i sigma own h' last K) /\
    (forall pi, source i pi (sigma,Running c K (State pre n)) es (sigma,Running last K (State post n))) /\
    shown i sigma own h' last K (State post n).
Proof.
  intros i sigma own h M n K a xs k last p c pre post es Free Moving Client.
  pose proof (projected_view i sigma (fun _ => c) K own h pre n (Normal (RVal VUnit)) Client) as View.
  destruct Client as ([_ Seen] & (G & Lead & Accounts & Tags) & _).
  assert (Tidy : NativeUnrBufferHost.tidy (actual i) own h) by (inversion Seen; assumption).
  assert (Read : fetch pre p = Some (arg_value xs)) by apply NativeCxxLogic.fetch_here.
  assert (Put : assign false pre p empty_args = Some post) by (apply NativeCxxLogic.assign_here; reflexivity).
  assert (Asgn : assign false (memory (image own h)) p empty_args = Some post) by (rewrite View; exact Put).
  assert (Plain : own (root p) = false) by exact Free.
  pose proof (NativeUnrBufferClient.assigned_view own false h p empty_args Plain) as Same.
  rewrite Asgn in Same. destruct (NativeUnrBufferClient.assigned _ _ _ _ _) as [h'|] eqn:As; [|discriminate].
  destruct (NativeUnrBufferHost.tidy_assigned _ _ _ _ _ _ _ _ Tidy Plain As Asgn) as [Out New].
  rewrite View in Out.
  assert (Physical : fetch (memory (client h)) p = Some (arg_value xs)).
  { rewrite <- (NativeUnrBufferClient.fetch_plain _ _ _ Plain),View. exact Read. }
  assert (Spot : resolve NativeUnrBufferSource.kernel_anatomy own h p = Some (Raw p)).
  { unfold resolve. unfold fetch in Physical.
    destruct (lookup _ _) as [cl|]; [|discriminate]. destruct (current _ _); [|discriminate].
    now rewrite Plain. }
  assert (First : forall a0, stepping i a0 (sigma,Running c K (State pre n)) =
    Some (Action Access,(sigma,Running (Write false p empty_args last) K (State pre n)))).
  { intros. unfold stepping,pace. cbn [snd fst step c NativeUnrMachine.perform memory].
    now rewrite Read,Moving. }
  assert (Second : forall a0, stepping i a0 (sigma,Running (Write false p empty_args last) K (State pre n)) =
    Some (ChangeCell false p empty_args,(sigma,Running last K (State post n)))).
  { intros. unfold stepping,pace. cbn [snd fst step NativeUnrMachine.perform memory]. now rewrite Put. }
  exists h'. split.
  - unfold es. econstructor 2 with
      (y' := at_host i sigma own h (Write false p empty_args last) K).
    + cbn [stepP at_table calls_table snd fst c].
      unfold NativeUnrBufferEndpoint.stepP, NativeUnrBufferEndpoint.advance, NativeUnrBufferHost.ppace.
      cbn [snd fst c NativeUnrBufferHost.pstep NativeUnrBufferHost.pperform].
      unfold NativeUnrBufferHost.whole.
      rewrite Plain,Spot. cbn [spot_fetch]. now rewrite Physical,Moving.
    + econstructor; [|constructor]. cbn [stepP at_table calls_table snd fst c].
      unfold NativeUnrBufferEndpoint.stepP, NativeUnrBufferEndpoint.advance, NativeUnrBufferHost.ppace.
      cbn [snd fst NativeUnrBufferHost.pstep NativeUnrBufferHost.pperform]. now rewrite As.
  - split.
    + intro pi. econstructor; [exact (First _)|]. econstructor; [exact (Second _)|constructor].
    + refine (returning i sigma (fun _ => last) K own h' post n (Normal (RVal VUnit)) New Out _ _).
      * exact (NativeUnrBufferTags.preserve_assign _ _ _ _ _ _ _ Tags Plain Put).
      * eexists. split; [|exact Accounts].
        exact (NativeUnrBufferJoin.LedNext _ _ _ _ _ _
          (NativeUnrBufferJoin.LedNext _ _ _ _ _ _ Lead (First (reply_at (actual i) n)))
          (Second (reply_at (actual i) n))).
Qed.

Lemma walks_together : forall y es z, host_walk y es z ->
  forall fs w, host_walk z fs w -> host_walk y (es ++ fs) w.
Proof.
  intros y es z Run. induction Run as [y|y e z es w Head _ Tail]; intros fs final Rest.
  - exact Rest.
  - econstructor; [exact Head|exact (Tail _ _ Rest)].
Qed.

Lemma paired_join : forall c K s d L t e F u,
  paired c K s d L t -> paired d L t e F u -> paired c K s e F u.
Proof.
  intros * First Next i sigma own h At.
  destruct (First i sigma own h At) as (es & saved & Quiet & Walk & Course & Seen).
  destruct (Next i sigma own saved Seen) as (fs & final & NoCost & Rest & More & Last).
  exists (es ++ fs),final. split.
  - unfold requests in *. now rewrite flat_map_app, Quiet, NoCost.
  - split; [exact (walks_together _ _ _ Walk _ _ Rest)|]. split; [|exact Last].
    intro pi. eapply course_app; [exact (Course pi)|exact (More pi)].
Qed.

Definition result_command op w s xs :=
  Leave (Leave (Leave (Return (RVal (enc_of_term (Prim op w s xs)))))).

Lemma using_vector : forall M n K call op w s xs f g h j last F u,
  f (at_cell (param_slot n)) = Load (at_cell n) g ->
  g (op_value op) = Load (at_cell (S n)) h ->
  h (target_type w s) = Load (at_cell (param_slot n)) j ->
  j (arg_value xs) = Write false (at_cell (param_slot n)) empty_args (result_command op w s xs) ->
  paired (result_command op w s xs) (Automatic (param_slot n) :: primitive_stack n call K)
    (State (arg_local M n op w s empty_args) (return_slot n)) last F u ->
  paired (Begin (arg_value xs) f) (primitive_stack n call K)
    (State (arg_heap M n op w s) (param_slot n)) last F u.
Proof.
  intros * Start Op TypeAt' Moving Rest i sigma own entry Client.
  assert (Free : own (param_slot n) = false).
  { pose proof (projected_view i sigma (fun _ => Begin (arg_value xs) f)
        (primitive_stack n call K) own entry _ _ (Normal (RVal VUnit)) Client) as View.
    destruct Client as ([_ Seen] & _).
    assert (Tidy : NativeUnrBufferHost.tidy (actual i) own entry) by (inversion Seen; assumption).
    destruct (NativeUnrBufferHost.tidy_declared _ _ VUnit _ Tidy) as [Free _].
    change (own (next (image own entry)) = false) in Free. rewrite View in Free. exact Free. }
  destruct (begin_terms _ _ _ _ M n op w s xs _ Start Op TypeAt' i sigma own entry Client)
    as (pre & old & Paid & Walk & Before & Loaded).
  destruct (move_terms i sigma own old (arg_heap M n op w s) (return_slot n)
    (Automatic (param_slot n) :: primitive_stack n call K) (param_slot n) xs j (result_command op w s xs)
    Free Moving Loaded) as (updated & Moved & During & Changed).
  destruct (Rest i sigma own updated Changed)
    as (post & final & Quiet & Done & After & State').
  exists (pre ++ [Action Access; ChangeCell false (at_cell (param_slot n)) empty_args] ++ post),final. split.
  - unfold requests in *. rewrite !flat_map_app, Paid, Quiet. reflexivity.
  - split.
    + exact (walks_together _ _ _ Walk _ _ (walks_together _ _ _ Moved _ _ Done)).
    + split; [|exact State'].
      intro pi. eapply course_app; [exact (Before pi)|]. eapply course_app; [exact (During pi)|exact (After pi)].
Qed.

Theorem build_primitive : forall M n K k op w s xs,
  paired (Invoke 235 (primitive_args op w s xs) k) K (State M n)
    (k (RVal (enc_of_term (Prim op w s xs)))) K (State M (return_slot n)).
Proof.
  intros *.
  destruct (prepare M n K k op w s xs) as (f & g & h & j & Entry & Begin & Op & Ty & Move).
  refine (paired_join _ _ _ _ _ _ _ _ _ Entry _).
  refine (using_vector _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin Op Ty Move _).
  unfold result_command,arg_local,arg_heap,primitive_stack.
  apply paired_leave. apply paired_leave. apply paired_leave.
  refine (paired_step _ _ _ (Action Control) _ _ _ _ _ _ _ _ eq_refl _);
    [split; [reflexivity|intros; exact (conj I eq_refl)]|intros E pick; reflexivity|apply paired_rest].
Qed.
