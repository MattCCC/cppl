(* A copy can fail after allocation. In that case the fresh name is
   consumed and released, and every pre-existing cell is restored.
   The argument is required only if element construction is reached. *)
From Stdlib Require Import List ZArith Bool Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxHeap NativeCxxHeapLogic
  NativeKernelFrameBuffer NativeKernelProgram NativeKernelSourceDispatch NativeSourceOctets
  NativeUnrTarget NativeUnrMachine NativeUnrPlatforms NativeUnrHost NativeUnrAnswering
  NativeUnrBufferMachine NativeUnrBufferLogic NativeUnrBufferSource
  NativeUnrBufferHost NativeUnrBufferJoin NativeUnrKernelMembers NativeUnrBufferReply
  NativeUnrBufferTags NativeUnrBufferSteps NativeUnrBufferIndex NativeUnrBufferReturn
  NativeUnrBufferReserve NativeUnrBufferPush NativeUnrBufferClosures NativeUnrBufferEndpoint
  NativeUnrBufferSize NativeUnrBufferSimple NativeUnrBufferClient NativeUnrBufferAgreement
  NativeUnrBufferContracts NativeUnrBufferAnswers NativeUnrBufferCalls NativeUnrBufferDefinitions NativeUnrBufferGrants
  NativeUnrBufferActive NativeUnrBufferLength NativeUnrIntegrated NativeUnrIntegratedAllocation
  NativeUnrFrameCleanup NativeUnrFrameGrowth.
From CppL Require NativeUnrBufferBound NativeUnrFrameHistory.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.
Module R := NativeUnrFrameHistory.
Local Abbreviation launch i sigma pi := (Calling point i sigma pi).
Local Abbreviation at_host E tau p := (Within point (E,(tau,p))).
Local Abbreviation F := kernel_anatomy.

Definition source E h l t xs cap v w :=
  makes E t xs cap (next (client h)) 0 = true ->
    spot_fetch h l = Some v /\ old_spot (next (autos h)) (next (blocks h)) l /\
    proper v = true /\ copying v <> CopyMoved /\ t <> RSpan /\
    match copy_gives E (S (next (client h))) v w with
    | Normal _ => converted kernel_layout t v w
    | Thrown _ => True
    end.

Local Lemma borrowed : forall E P own h c a g data xs cap q,
  let t := RClass c in let n := next (client h) in
  kept E own h -> own a = true -> buffer_at E t a g data xs cap h ->
  answers_as E P n t (cap - length xs) ->
  (forall ds, serve P (S n) 0 ds = serve E (S n) 0 ds) ->
  whole own q = false -> append_at P own h a (RLoc q) <> Some Undefined ->
  exists v w, source E h (spot_at own h q) t xs cap v w.
Proof.
  intros E P own h c a g data xs cap q t n Valid Own At Answers Next Part Defined.
  destruct (makes E t xs cap n 0) eqn:Make.
  2: { exists VUnit,VUnit. unfold source. fold n. congruence. }
  pose proof (push_back_copy_wrong E P own t a g data xs cap q h Valid Own At Answers Next Make
    (ltac:(discriminate))) as Wrong.
  destruct (fetch (memory (view F own h)) q) as [v|] eqn:Read.
  2: { exact (False_rect _ (Defined (Wrong I 0))). }
  assert (Good : proper v = true).
  { destruct (proper v); [reflexivity|]. exact (False_rect _ (Defined (Wrong (or_introl eq_refl) 0))). }
  assert (Live : copying v <> CopyMoved).
  { intro Moved. exact (Defined (Wrong (or_intror (or_introl Moved)) 0)). }
  assert (Converted : exists w, match copy_gives E (S n) v w with
     | Normal _ => converted kernel_layout t v w | Thrown _ => True end).
  { destruct (copy_returns E (S n) v) eqn:Returns.
    - destruct (coerce kernel_layout conversion_depth t v) as [w|] eqn:Convert.
      + exists w. rewrite (copy_returned E (S n) v w Returns). exact (converted_class kernel_layout c v w Convert).
      + exfalso. apply Defined. apply Wrong. right; right. exact (conj eq_refl (conj Returns eq_refl)).
    - destruct (copy_thrown E (S n) v v Returns) as [e Eq]. exists v. rewrite Eq. exact I. }
  destruct Converted as [w Convert].
  exists v,w. intros _. unfold spot_at. destruct (resolve F own h q) as [l|] eqn:Resolved.
  - rewrite (resolve_reads own h q l Resolved (whole_false _ _ Part)) in Read.
    split; [exact Read|]. split; [exact (resolve_old E own _ _ _ _ Valid Resolved)|].
    split; [exact Good|]. split; [exact Live|]. split; [unfold t; discriminate|exact Convert].
  - rewrite (resolve_none own h q Resolved) in Read. discriminate.
Qed.

Definition argument E h own t xs cap d ns c' rw :=
  let c := next (client h) in
  match d with
  | DCopy q =>
      let l := spot_at own h q in
      exists v w, source E h l t xs cap v w /\
        ns = looked l v ++ copy_notes E (S c) v /\
        c' = copy_clock (S c) v /\ rw = copy_gives E (S c) v w
  | DMove v => ns = [] /\ c' = S c /\ rw = Normal (made_of t v)
  | _ => False
  end.

Definition outcome E h t a g data xs cap ns c' rw :=
  pushed_back E t a g data xs cap (memory (client h)) (next (client h))
    (memory (autos h)) (memory (blocks h)) (next (blocks h)) ns c' rw.

(* Whether a fresh array actually came into existence, even if its
   first element did not finish construction. *)
Definition obtained E h t (xs : list value) cap :=
  if length xs <? cap then 0 else
    match serve E (next (client h)) 0 [Slots t (object_size E t) (Z.of_nat (S (length xs)))] with
    | Some _ => 0
    | None => 1
    end.

Local Lemma restored : forall E h t a g data xs cap ns c' rw ms u r,
  (Z.of_nat (S (length xs)) <= max_size E t)%Z ->
  outcome E h t a g data xs cap ns c' rw ms u r ->
  (forall v, r = Normal v -> v = HVal VUnit) /\ memory (autos u) = memory (autos h) /\
  forall ex, r = Thrown ex ->
    memory (client u) = memory (client h) /\ memory (blocks u) = memory (blocks h) /\
    next (blocks u) = next (blocks h) + obtained E h t xs cap.
Proof.
  intros E h t a g data xs cap ns c' rw ms u r Fits Post.
  unfold outcome,pushed_back in Post. cbv zeta in Post. destruct Post as [n Post].
  unfold obtained. destruct (Nat.ltb (length xs) cap).
  1: destruct rw.
  3: pose proof (valid_count_frame E t _ Fits) as Limit;
     assert (Short : Z.of_nat (length xs) <> max_frame (object_size E t)) by lia;
     rewrite (proj2 (Z.eqb_neq _ _) Short) in Post;
     destruct (serve E (next (client h)) 0
       [Slots t (object_size E t) (Z.of_nat (S (length xs)))]) as [denied|].
  4: destruct rw.
  1: destruct Post as (-> & b & _ & _ & -> & _).
  2-5: destruct Post as (-> & _ & -> & _).
  all: split; [intros; congruence|]; split; [reflexivity|].
  all: intros ex Eq; try discriminate Eq.
  all: split; [reflexivity|]; split; [reflexivity|]; cbn [blocks next]; lia.
Qed.

Definition appended prior i sigma pi es E tau j args k K own h :=
  exists p v d t g data xs cap ns c' rw gs ms u r,
    args = [RLoc p;v] /\ push j v d /\ buffer_at E t (root p) g data xs cap h /\
    argument E h own t xs cap d ns c' rw /\
    bruns E (kernel_buffer E) (started_at E (Pending j args k K own h)) gs ms
      (NativeUnrBufferBound.finish u r) /\
    outcome E h t (root p) g data xs cap ns c' rw ms u r /\
    completed prior i sigma pi es E tau k K own h gs u r /\
    memory (autos u) = memory (autos h) /\
    forall ex, r = Thrown ex ->
      memory (client u) = memory (client h) /\ memory (blocks u) = memory (blocks h) /\
      R.releases gs = obtained E h t xs cap /\ next (blocks u) = next (blocks h) + R.releases gs.

Local Lemma member : forall prior i sigma pi es E tau j p arg d k K own h,
  let H := integrated prior in let s := launch i sigma pi in
  start H source_octets (symbol i) s ->
  NativeUnrTarget.path H s es (at_host E tau (PRunning (Invoke j [RLoc p;arg] k) K own h)) ->
  join own j [RLoc p;arg] = JMember -> push j arg d ->
  whole own p = true -> fair own d = true ->
  appended prior i sigma pi es E tau j [RLoc p;arg] k K own h.
Proof.
  intros prior i sigma pi es E tau j p arg d k K own h H s Start Path J D Whole Fair.
  destruct (NativeUnrIntegrated.inside prior _ _ _ _ _ _ Start Path)
    as (events & _ & _ & _ & _ & _ & [_ All] & W).
  destruct (All _ _ W) as (_ & [rho draw] & View & _).
  set (i' := NativeUnrFreshHost.prepare prior i) in *.
  destruct (observed_invoke _ _ _ _ _ _ _ _ _ _ View) as (Ow & _ & -> & T & G & Ac & Led).
  set (E := allocator (environment i')) in *.
  pose proof (object_held own G p (fun a X => proj1 (Ac a X)) Whole) as [_ Held].
  assert (Check : checking i').
  { destruct (split_call i') as [Def|Active]; [|exact Active].
    rewrite (definition_objects _ _ _ Ow Def Led) in Held. contradiction. }
  destruct (push_marked j arg d D) as [Mk [De Plain]].
  destruct (held_cell E own h p T Whole) as [Missing|(t & g & data & xs & cap & At & Vec)].
  { exact (False_rect _ (checked_method _ _ _ _ _ _ _ _ _ Check Ow Led Plain
      (push_missing _ (reply_at (environment i')) _ _ _ _ _ D Missing))). }
  assert (Tags : tagged own (memory (view F own h))).
  { destruct View as (_ & _ & _ & [_ Seen] & _ & _ & _ & Tags).
    cbn [snd] in Seen. inversion Seen; subst. exact Tags. }
  apply andb_prop in Whole as [Own Empty].
  assert (Root : NativeCxxValue.path p = []) by (destruct (NativeCxxValue.path p); [reflexivity|discriminate]).
  pose proof (view_buffer E own _ _ _ _ _ _ _ Own At) as Cell.
  destruct (tagged_class _ _ _ _ _ _ Tags Own Cell) as [c ->].
  set (t := RClass c) in *.
  assert (Fits : (Z.of_nat (S (length xs)) <= max_size E t)%Z).
  { destruct (kept_push_fits _ _ _ _ _ _ _ _ _ (proj1 T) Own At) as [Spare|Within]; [|exact Within].
    destruct (kept_within _ _ _ _ _ _ _ _ _ (proj1 T) Own At); lia. }
  set (m := Pending j [RLoc p;arg] k K own h).
  assert (Joint : joint_of (NativeUnrBufferJoin.member E) m =
    Joint (text_of j d own h (root p) t BReturn) (cap - length xs)
      (fun z r => option_map (fun v => (v,own,z)) (handed (root p) g data (length xs) r))).
  { unfold joint_of, m. cbn [p_held p_store p_index p_args]. unfold NativeUnrBufferJoin.member.
    rewrite Mk, (proj1 At). cbn [push_mark Marks.mark_role].
    rewrite De, header_parts_header, Nat2Z.id, room_header. destruct D; reflexivity. }
  assert (Contract : exists ns c' rw, argument E h own t xs cap d ns c' rw /\
    bwp E (kernel_buffer E) (text_of j d own h (root p) t) h
      (outcome E h t (root p) g data xs cap ns c' rw)).
  { destruct D as [q|v].
    - set (P := replying (environment i') (answers i' m)).
      assert (Good : append_at P own h (root p) (RLoc q) <> Some Undefined).
      { intro Wrong. apply (checked_method _ _ _ _ _ _ _ _ (answers i' m) Check Ow Led Plain).
        refine (deed_back _ _ _ _ _ _ p _ _ Mk De (ex_intro _ t (ex_intro _ xs Vec)) _).
        unfold append_at in Wrong.
        rewrite <- (push_current P _ _ _ _ p _ _ _ (CopyArg q) Root Cell Vec) in Wrong. exact Wrong. }
      pose proof (header_answers i' m t (cap - length xs) (ltac:(fold E; rewrite Joint; reflexivity))) as Ans.
      destruct (borrowed E P own h c _ _ _ _ _ q (proj1 T) Own At Ans
        (member_pol_serves E (answers i' m) (next (client h)) (j_room (joint_of (NativeUnrBufferJoin.member E) m))
          (S (next (client h))) (Nat.neq_succ_diag_l _) eq_refl 0)
        (proj1 (negb_true_iff _) Fair) Good) as [v [w Src]].
      exists (looked (spot_at own h q) v ++ copy_notes E (S (next (client h))) v),
        (copy_clock (S (next (client h))) v),(copy_gives E (S (next (client h))) v w).
      split; [exists v,w; exact (conj Src (conj eq_refl (conj eq_refl eq_refl)))|].
      destruct h as [[M n] [A a] [B b] op part].
      exact (push_back_copy_contract E t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ At Src).
    - exists [],(S (next (client h))),(Normal (made_of t v)). split.
      + exact (conj eq_refl (conj eq_refl eq_refl)).
      + destruct h as [[M n] [A a] [B b] op part].
        exact (push_back_move_contract E t _ _ _ _ _ _ _ _ _ _ _ _ _ _ At (made_settled c v)). }
  destruct Contract as (ns & c' & rw & Arg & WP).
  destruct (NativeUnrBufferBound.ends _ _ _ _ _ WP) as (gs & ms & u & r & Run & _ & Post).
  assert (Started : bruns E (kernel_buffer E) (started_at E m) gs ms (NativeUnrBufferBound.finish u r)).
  { unfold started_at. now rewrite Joint. }
  destruct (restored _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fits Post) as (Unit & Autos & Rollback).
  assert (Done : completed prior i sigma pi es E tau k K own h gs u r).
  { refine (return_unit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Start Path J Started Unit _).
    fold m. rewrite Joint. reflexivity. }
  exists p,arg,d,t,g,data,xs,cap,ns,c',rw,gs,ms,u,r.
  split; [reflexivity|]. split; [exact D|]. split; [exact At|]. split; [exact Arg|].
  split; [exact Started|]. split; [exact Post|]. split; [exact Done|]. split; [exact Autos|].
  intros ex Failed. destruct (Rollback _ Failed) as [Client [Blocks Count]].
  split; [exact Client|]. split; [exact Blocks|].
  pose proof (proj2 Done) as Balance. unfold R.keys in Balance. rewrite Blocks in Balance. lia.
Qed.

Theorem push_back : forall prior i sigma pi es E tau j args k K own h,
  let H := integrated prior in let s := launch i sigma pi in
  start H source_octets (symbol i) s ->
  NativeUnrTarget.path H s es (at_host E tau (PRunning (Invoke j args k) K own h)) ->
  (j = 96 \/ j = 97)%positive -> join own j args = JMember ->
  appended prior i sigma pi es E tau j args k K own h.
Proof.
  intros prior i sigma pi es E tau j args k K own h H s Start Path Id J.
  assert (Ne : j <> 89%positive) by (destruct Id as [->| ->]; discriminate).
  destruct (classified own j args Ne J) as [Cases|(mk & deed & p & Kind & _)].
  - destruct Cases; try solve [destruct Id; discriminate].
    + eapply member; [exact Start|exact Path|exact J|constructor|assumption|].
      now apply negb_true_iff.
    + eapply member; [exact Start|exact Path|exact J|constructor|assumption|reflexivity].
  - destruct Kind; destruct Id; discriminate.
Qed.
