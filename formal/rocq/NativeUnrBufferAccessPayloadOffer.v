(* The earlier marked invocation is recovered from the offered row's
   own history. There is a strict clock decrease even if a storage
   request on that history raised an exception. *)
From Stdlib Require Import List Arith ZArith Relations.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeKernelProgram NativeKernelEncoding NativeKernelSourceDispatch NativeUnrTarget
  NativeUnrMachine NativeUnrHost NativeUnrMarks NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrScope
  NativeUnrBufferJoin NativeUnrBufferEndpoint NativeUnrBufferReview NativeUnrBufferStack
  NativeUnrBufferDefinitions NativeUnrBufferActive NativeUnrBufferInput NativeUnrBufferProjections
  NativeUnrBufferAccessPayload NativeUnrBufferAccessSubscript NativeUnrBufferDirect
  NativeUnrBufferOrigins NativeUnrBufferStructural NativeUnrBufferAccessTransfer.
From CppL Require NativeUnrLibrary NativeUnrRun.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module L := NativeUnrLibrary.
Local Abbreviation enter := (NativeUnrHost.entered captured).
Local Abbreviation marks := NativeUnrRun.kernel_marks.

Lemma append_entry : forall i G sigma p j r k K s,
  checking i -> owed i -> led i G (sigma,Running (Invoke j [RLoc p;r] k) K s) ->
  (j = 96%positive \/ j = 97%positive) ->
  enter j [RLoc p;r] = Load p (append_body p r).
Proof.
  intros * Check Ow Run Push.
  pose proof (LedNext i _ _ (reply_at (environment i) 0) (Action Control)
    (sigma,Running (enter j [RLoc p;r]) (Caller k :: K) s) Run eq_refl) as Here.
  pose proof (checking_fault _ _ _ _ _ _ Control Check Ow Here) as Ok.
  destruct Push as [->| ->]; destruct r;
    first [reflexivity|exact (False_rect _ (Ok eq_refl))].
Qed.

Lemma append_invalid : forall p r M cl xs v fs f rest o t u rows,
  read_operand M r v -> ~ payload v ->
  safe_operand r ->
  coerce kernel_layout conversion_depth (RClass cl) v = Some (VObj cl fs) ->
  path_get (PField f :: rest) (VObj cl fs) = Some (VMap o t u rows) ->
  ~ receiver_ready payload M (VVec (RClass cl) xs) (append_body p r).
Proof.
  intros * Input No Safe Convert Table Good.
  change (after_request payload M (List.length xs)
    (L.into kernel_layout (RClass cl) r
      (fun w => Write true p (VVec (RClass cl) (xs ++ [w])) (Return (RVal VUnit))))) in Good.
  destruct r as [w|q|q]; [| |contradiction].
  - cbn [read_operand] in Input. subst w. rewrite value_appended,Convert in Good.
    assert (At : nth_error (xs ++ [VObj cl fs]) (List.length xs) = Some (VObj cl fs)).
    { rewrite nth_error_app2, Nat.sub_diag; [reflexivity|apply le_n]. }
    pose proof (Good _ At _ _ Table) as FalseNode. discriminate.
  - exact (No (Good _ Input)).
Qed.

(* A request ticks on either outcome, including storage failure. *)
Lemma acquire_earlier : forall i G sigma ds k K s H tau q h J t,
  checking i -> owed i -> led i G (sigma,Running (Acquire ds k) K s) ->
  follows i (G,(sigma,Running (Acquire ds k) K s)) (H,(tau,Running (Load q h) J t)) ->
  next s < next t.
Proof.
  intros * Check Ow Run Walk. apply clos_rt_rt1n in Walk.
  inversion Walk as [|[D [mu x]] z Edge Rest].
  destruct Edge as [Eq (resp & e & Step)]. cbn [fst snd] in Eq,Step. subst D.
  pose proof (LedNext i _ _ _ _ _ Run Step) as Next.
  apply clos_rt1n_rt in Rest.
  pose proof (O.later_bound _ _ (proj2 (suffix_later _ _ _ Check Ow Rest Next))) as Later.
  change (clock_of x <= next t) in Later.
  unfold stepping,pace in Step. cbn [snd NativeUnrMachine.step perform] in Step.
  destruct (serve _ _ _ _); injection Step as _ _ <-; exact Later.
Qed.

Lemma receiver_earlier : forall i H sigma p r K s cl xs G tau q h J t,
  checking i -> owed i -> ~ O.whole q -> O.whole p ->
  fetch (memory s) p = Some (VVec (RClass cl) xs) ->
  led i H (sigma,Running (Load p (append_body p r)) K s) ->
  follows i (H,(sigma,Running (Load p (append_body p r)) K s))
    (G,(tau,Running (Load q h) J t)) -> next s < next t.
Proof.
  intros * Check Ow Diff Whole Fetch Run Walk.
  apply clos_rt_rt1n in Walk. inversion Walk as [|[D [mu x]] z Edge Rest].
  - exfalso. apply Diff. congruence.
  - destruct Edge as [Eq (resp & e & Step)]. cbn [fst snd] in Eq,Step. subst D.
    pose proof (LedNext i _ _ _ _ _ Run Step) as Next.
    unfold stepping,pace in Step. cbn [snd NativeUnrMachine.step perform] in Step.
    rewrite Fetch in Step. injection Step as _ _ <-. apply clos_rt1n_rt in Rest.
    eapply acquire_earlier; [exact Check|exact Ow|exact Next|exact Rest].
Qed.

(* Extract the actual prior receiver on the history supplied by the
   offer. That history need not be the one selected for the later read. *)
Theorem earlier_bad_receiver : forall i G sigma q h J t a,
  checking i -> owed i -> ~ O.whole q ->
  row_map (G,(sigma,Running (Load q h) J t)) i a ->
  exists H tau p u K s,
    bad_receiver payload i a (H,(tau,Running (Load p u) K s)) /\
    follows i (H,(tau,Running (Load p u) K s)) (G,(sigma,Running (Load q h) J t)) /\
    next s < next t.
Proof.
  intros * Check Ow Diff Bad.
  destruct (map_operand _ _ _ Check Ow Bad) as
    (B & tau & p & j & r & k & K & s & cl & xs & v & fs & f & rest & o & d & u & rows &
     Run & Walk & Object & Root & Push & Fetch & Input & Convert & Table & No & Form).
  pose proof (append_entry _ _ _ _ _ _ _ _ _ Check Ow Run Push) as Entry.
  set (H := ghosted B (Running (Invoke j [RLoc p;r] k) K s)).
  assert (Member : mark_member marks j = true) by (destruct Push as [->| ->]; reflexivity).
  assert (Grant : O.grant H = Some a /\ object_place H p).
  { unfold H, ghosted, O.after. rewrite (member_not_new _ Member),Member.
    cbn [O.grant O.grant_of O.grants O.receiver O.cell_of].
    rewrite (proj2 (O.wholeb_whole p) (proj1 Object)). split; [now rewrite Root|exact Object]. }
  assert (Left : follows i (H,(tau,Running (Load p (append_body p r)) (Caller k::K) s))
    (G,(sigma,Running (Load q h) J t))).
  { apply clos_rt_rt1n in Walk. inversion Walk as [|[D y] z Edge Rest].
    destruct Edge as [Eq (resp & e & Step)]. cbn [fst snd] in Eq,Step. subst D.
    injection Step as _ <-. rewrite Entry in Rest. now apply clos_rt1n_rt. }
  assert (Here : led i H (tau,Running (Load p (append_body p r)) (Caller k::K) s)).
  { rewrite <- Entry. exact (LedNext i _ _ (reply_at (environment i) 0) (Action Control)
      (tau,Running (enter j [RLoc p;r]) (Caller k::K) s) Run eq_refl). }
  exists H,tau,p,(append_body p r),(Caller k :: K),s.
  split; [|exact (conj Left (receiver_earlier _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Check Ow Diff
    (proj1 Object) Fetch Here Left))].
  pose proof (held_automatic _ _ _ _ _ _ _ _ Check Ow Run (proj2 Object) Fetch) as [_ [Bound _]].
  exists H,tau,p,(append_body p r),(Caller k :: K),s,(VVec (RClass cl) xs).
  rewrite Root in Bound. refine (conj eq_refl (conj Here (conj (proj1 Grant)
    (conj (proj2 Grant) (conj Root (conj Bound (conj Fetch _))))))).
  eapply append_invalid; [exact Input|exact No| |exact Convert|exact Table].
  destruct Form as [->|(b & -> & Safe & _ )]; [exact I|exact Safe].
Qed.



Theorem prior_map_decreases : forall z i a, checking i -> owed i -> prior_row_map z i a ->
  exists u, bad_receiver payload i a u /\ follows i u z /\
    clock_of (snd (snd u)) < clock_of (snd (snd z)).
Proof.
  intros * Check Ow (G & sigma & q & h & K & s & Diff & Walk & Bad).
  destruct (earlier_bad_receiver _ _ _ _ _ _ _ _ Check Ow Diff Bad)
    as (H & tau & p & k & J & t & Terminal & Left & Earlier).
  exists (H,(tau,Running (Load p k) J t)). split; [exact Terminal|].
  split; [eapply rt_trans; [exact Left|exact Walk]|].
  destruct Terminal as (H' & tau' & p' & k' & J' & t' & v & Eq & Here & _).
  injection Eq as <- <- <- <- <- <-.
  pose proof (proj1 (suffix_later _ _ _ Check Ow Left Here)) as Before.
  exact (Nat.lt_le_trans _ _ _ Earlier (O.later_bound _ _
    (proj2 (suffix_later _ _ _ Check Ow Walk Before)))).
Qed.
