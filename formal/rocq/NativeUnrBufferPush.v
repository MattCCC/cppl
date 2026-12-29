(* The member's growth request and a possible copy have distinct clocks.
   Retain the detailed contract until the caller can account for either
   refusal. In particular copying an empty box can throw after a grant. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelProgram NativeKernelSourceDispatch NativeUnrTarget NativeUnrMachine NativeUnrPlatforms
  NativeUnrHost NativeUnrEveryPlatform NativeUnrScope NativeUnrBufferMachine NativeUnrBufferSource
  NativeUnrBufferLogic NativeUnrBufferContracts NativeUnrBufferAgreement NativeUnrBufferHost
  NativeUnrBufferJoin NativeUnrKernelMembers NativeUnrBufferCalls NativeUnrBufferEndpoint
  NativeUnrBufferSteps NativeUnrBufferReturn NativeUnrBufferSize.
From CppL Require Import NativeUnrBufferClient NativeUnrBufferSimple.
From CppL Require Import NativeCxxHeapLogic NativeUnrBufferReply NativeUnrBufferIndex.
From CppL Require Import NativeKernelFrameBuffer NativeUnrBufferEnd NativeUnrBufferFailure.
From CppL Require Import NativeUnrBufferReserve NativeCxxLogic.
From CppL Require NativeUnrRun NativeUnrBufferBound NativeUnrSource NativeUnrLibrary.
From CppL Require Import NativeUnrBufferTags.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation F := kernel_anatomy.
Local Abbreviation marks := NativeUnrRun.kernel_marks.

Definition timing (c : nat) (ms : list note) (h' : hstore) (r : ending hrv) :=
  c < next (client h') /\
  match r with
  | Normal _ => True
  | Thrown e => storage_failure e = true -> denied c (next (client h')) ms e
  end.

Lemma copy_refusal : forall E c v w e,
  copy_gives E (S c) v w = Thrown e -> storage_failure e = true ->
  In (Acquired (S c) (copy_needs v) (Some e)) (copy_notes E (S c) v) /\ S c < copy_clock (S c) v.
Proof.
  intros E c v w e. unfold copy_gives, copy_notes, copy_clock.
  destruct (copy_asks v); [|discriminate].
  destruct (serve E (S c) 0 (copy_needs v)) as [x|].
  - intros H _. injection H as ->. split; [left; reflexivity|lia].
  - destruct (copying v); try discriminate. intros H. injection H as <-. discriminate.
Qed.

Lemma push_timing : forall E t a g data xs cap M c A B m ns c' rw ms h' res,
  (List.length xs < cap \/ (Z.of_nat (S (List.length xs)) <= max_size E t)%Z) ->
  c < c' ->
  (forall e, rw = Thrown e -> storage_failure e = true ->
     exists ds, In (Acquired (S c) ds (Some e)) ns /\ S c < c') ->
  pushed_back E t a g data xs cap M c A B m ns c' rw ms h' res -> timing c ms h' res.
Proof.
  intros E t a g data xs cap M c A B m ns c' rw ms h' res Fits Lt Copy P.
  unfold pushed_back in P. cbv zeta in P. destruct P as [n' P].
  destruct (Nat.ltb_spec (List.length xs) cap) as [Room|Full].
  - destruct rw as [x|e].
    + destruct P as (-> & b & _ & _ & -> & _). split; [exact Lt|exact I].
    + destruct P as (-> & -> & -> & _). split; [exact Lt|].
      intros Storage. destruct (Copy e eq_refl Storage) as (ds & I & Later).
      apply (NoCopy _ _ _ _ (S c) ds); [right; right; exact I | cbn [next client]; lia].
  - destruct (Z.eqb_spec (Z.of_nat (List.length xs)) (max_frame (object_size E t))) as [Eq|Ne].
    { exfalso. pose proof (max_size_frame E t). lia. }
    destruct (serve E c 0 [Slots t (object_size E t) (Z.of_nat (S (List.length xs)))]) as [e|].
    + destruct P as (-> & -> & -> & _). split; [apply Nat.lt_succ_diag_r|].
      intros _. apply (NoStorage _ _ _ _ 0 t (object_size E t) (Z.of_nat (S (List.length xs))));
        [right; right; left; reflexivity | apply Nat.lt_succ_diag_r].
    + destruct rw as [x|e].
      * destruct P as (-> & _ & -> & _). split; [exact Lt|exact I].
      * destruct P as (-> & -> & -> & _). split; [exact Lt|].
        intros Storage. destruct (Copy e eq_refl Storage) as (ds & I & Later).
        apply (NoCopy _ _ _ _ (S c) ds); [right; right; right; exact I | cbn [next client]; lia].
Qed.

Lemma move_timing : forall E own t a g data xs cap v h,
  kept E own h -> own a = true -> buffer_at E t a g data xs cap h -> settled kernel_layout t v ->
  bwp E (kernel_buffer E) (member_call F 97 true true true (at_cell a) [HVal v]) h (timing (next (client h))).
Proof.
  intros E own t a g data xs cap v [[M c] [A n] [B m] op q] K Ow H Sv.
  eapply bwp_mono; [exact (push_back_move_contract E t a g data xs cap v M c A n B m op q H Sv)|].
  intros ms h' res P. eapply push_timing; [exact (kept_push_fits E own _ _ _ _ _ _ _ K Ow H)
    | apply Nat.lt_succ_diag_r | | exact P]. intros e Eq. discriminate Eq.
Qed.

Lemma copy_timing : forall E own t a g data xs cap l v w h,
  kept E own h -> own a = true -> buffer_at E t a g data xs cap h ->
  (makes E t xs cap (next (client h)) 0 = true ->
     spot_fetch h l = Some v /\ old_spot (next (autos h)) (next (blocks h)) l /\
     proper v = true /\ copying v <> CopyMoved /\ t <> RSpan /\
     match copy_gives E (S (next (client h))) v w with Normal _ => converted kernel_layout t v w | Thrown _ => True end) ->
  bwp E (kernel_buffer E) (member_call F 96 true true true (at_cell a) [HLoc l]) h (timing (next (client h))).
Proof.
  intros E own t a g data xs cap l v w [[M c] [A n] [B m] op q] K Ow H Src.
  eapply bwp_mono; [exact (push_back_copy_contract E t a g data xs cap l v w M c A n B m op q H Src)|].
  intros ms h' res P. eapply push_timing; [exact (kept_push_fits E own _ _ _ _ _ _ _ K Ow H)| | |exact P].
  - cbn [next client]. unfold copy_clock. destruct (copy_asks v); lia.
  - intros e Eq Storage. destruct (copy_refusal E c v w e Eq Storage) as [I Lt].
    exists (copy_needs v). split; [apply in_or_app; right; exact I | exact Lt].
Qed.

Inductive push : positive -> rv -> deed -> Prop :=
| CopyArg q : push 96 (RLoc q) (DCopy q)
| MoveArg v : push 97 (RVal v) (DMove v).
Definition push_mark (j : positive) := Marks.Mark "FrameBuffer" (Marks.Method "push_back") [Pos.eqb j 97].
Lemma push_marked : forall j arg d, push j arg d ->
  Marks.mark_at marks j = Some (push_mark j) /\ deed_of (push_mark j) [arg] = Some d /\
  Marks.mark_begins marks j = false.
Proof. intros j arg d D. destruct D; vm_compute; repeat split. Qed.

Lemma push_missing : forall i pi j arg d p s, push j arg d -> fetch (memory s) p = None ->
  comes_back i pi j [RLoc p;arg] s Undefined.
Proof.
  intros i pi j arg d p s D Miss. destruct (push_marked j arg d D) as [Mk _].
  refine (meets_back i pi j _ (operation_of i pi d p) _ s Undefined
    (entered_member j _ _ Mk) _ _).
  - destruct D.
    + change (meets_at i pi (operation_of i pi (DCopy q) p)
        (NativeUnrLibrary.call_method kernel_layout MPushBack (RLoc p) [RLoc q]) s).
      apply meets_method. cbn [In]. tauto.
    + change (meets_at i pi (operation_of i pi (DMove v) p)
        (NativeUnrLibrary.call_method kernel_layout MPushBack (RLoc p) [RVal v]) s).
      apply meets_method. cbn [In]. tauto.
  - destruct D; cbn [operation_of X.call_method X.located]; unfold X.append, X.chain, X.load; rewrite Miss; reflexivity.
Qed.

(* The prvalue and the lvalue copy can tick the clock but do not modify
   the receiver before the structural write, even for b.push_back(b[i]). *)
Lemma into_class_memory : forall E j arg d c s t w, push j arg d ->
  X.into E kernel_layout (RClass c) arg 0 s = Some (Returned t w) -> memory t = memory s.
Proof.
  intros E j arg d c s t w D.
  assert (Init : forall u v, X.initialize E kernel_layout (RClass c) v 0 u = Some (Returned t w) ->
       memory t = memory u).
  { intros u v. rewrite (machine_initialize_unranged kernel_layout E (RClass c) v eq_refl).
    unfold X.of_option, X.ret, X.undefined. destruct (coerce kernel_layout conversion_depth (RClass c) v); congruence. }
  destruct D as [q|v]; [|apply Init].
  cbn [X.into X.obtain]. unfold X.chain.
  destruct (read_outcome (RLoc q) s) as [Bad|(v & R)]; cbn [X.read] in *; [rewrite Bad; discriminate|].
  rewrite R. unfold X.copy, X.chain, X.acquire.
  destruct (copying v); try discriminate; try destruct (owns_storage v);
    try destruct (serve E (next s) 0 (copy_needs v)); try discriminate;
    first [apply (Init s v) | apply (Init (State (memory s) (S (next s))) v)].
Qed.

Lemma push_current : forall E j arg d c p s g xs, push j arg d ->
  NativeCxxValue.path p = [] -> lookup (root p) (memory s) = Some (Cell g (VVec (RClass c) xs)) ->
  fetch (memory s) p = Some (VVec (RClass c) xs) ->
  X.call_method E kernel_layout MPushBack (RLoc p) [arg] 0 s =
  X.call_method E kernel_layout MPushBack (RLoc (at_cell (root p))) [arg] 0 s.
Proof.
  intros E j arg d c [a ver path] s g xs D Wh L Vec. cbn [NativeCxxValue.path] in Wh. subst path.
  cbn [root] in L |- *. unfold fetch in Vec. cbn [root] in Vec. rewrite L in Vec.
  destruct ver as [g'|]; [|reflexivity]. cbn [current version generation] in Vec.
  destruct (Nat.eqb_spec g' g) as [->|]; [|discriminate Vec].
  cbn [X.call_method X.located]. unfold X.append, X.chain, X.load, fetch.
  cbn [root at_cell]. rewrite L. cbn [current version generation at_cell NativeCxxValue.path contents path_get].
  rewrite Nat.eqb_refl. cbn [NativeCxxValue.path contents path_get]. unfold X.acquire.
  destruct (serve _ _ _ _); [reflexivity|].
  destruct (X.into E kernel_layout (RClass c) arg 0 (State (memory s) (S (next s))))
    as [[t w| | |]|] eqn:Into; try reflexivity.
  unfold X.store, assign. cbn [root at_cell]. rewrite (into_class_memory _ _ _ _ _ _ _ _ D Into).
  cbn [memory]. rewrite L. cbn [current version generation at_cell]. rewrite Nat.eqb_refl. reflexivity.
Qed.

Definition append_at (P : platform) own h a arg :=
  X.call_method P kernel_layout MPushBack (RLoc (at_cell a)) [arg] 0 (view F own h).

(* The argument in the agreement theorem may already be converted. Use
   the original argument at the caller boundary, including failed reads. *)
Definition push_run (E P : platform) own h a arg (prog : (hrv -> bcommand) -> bcommand) :=
  append_at P own h a arg = Some Undefined \/
  exists gs ns h' res, bruns E (kernel_buffer E) (BRunning (prog BReturn) [] h) gs ns
    (NativeUnrBufferBound.finish h' res) /\ Forall defined gs /\ tidy E own h' /\
    timing (next (client h)) ns h' res /\
    match res with
    | Normal r => r = HVal VUnit /\ append_at P own h a arg = Some (Returned (view F own h') (RVal VUnit))
    | Thrown e => memory (view F own h') = memory (view F own h) /\
        append_at P own h a arg = Some (Raised (view F own h') e)
    end.

Lemma from_push : forall E P own h a arg prog t g data xs cap v arg',
  tidy E own h ->
  append_at P own h a arg = append_at P own h a arg' ->
  bwp E (kernel_buffer E) prog h (timing (next (client h))) ->
  bwp E (kernel_buffer E) prog h (pushed_agrees E P own t a g data xs cap v arg' h) ->
  push_run E P own h a arg prog.
Proof.
  intros E P own h a arg prog t g data xs cap v arg' T Eq Time Agree.
  destruct (ends_together E prog h _ _ Time Agree) as (gs & ns & h' & res & Run & Safe & When & Post).
  right. exists gs,ns,h',res. split; [exact Run|]. split; [exact Safe|].
  assert (Names : forall x, own x = true -> x < next (client h')).
  { intros x X. exact (Nat.lt_trans _ _ _ (proj2 T x X) (proj1 When)). }
  destruct res as [r|e]; unfold pushed_agrees in Post.
  - destruct Post as (R & (data' & cap' & B & K) & Lib).
    split; [exact (conj K Names)|]. split; [exact When|]. split; [exact R|]. rewrite Eq. exact (Lib 0).
  - destruct Post as (_ & K & Mem & Lib). split; [exact (conj K Names)|]. split; [exact When|].
    split; [exact Mem|]. rewrite Eq. exact (Lib 0).
Qed.

Lemma made_settled : forall c v, settled kernel_layout (RClass c) (made_of (RClass c) v).
Proof.
  intros c v. unfold made_of. destruct (coerce kernel_layout conversion_depth (RClass c) v) as [w|] eqn:C.
  - exact (proj2 (proj2 (converted_class kernel_layout c v w C))).
  - apply (coerce_elemental kernel_layout (RClass c) (VObj c []) _ eq_refl).
    change ((if Pos.eqb c c then Some (VObj c []) else None) = Some (VObj c [])).
    rewrite Pos.eqb_refl. reflexivity.
Qed.

Lemma move_run : forall E P own h c a g data xs cap v,
  let t := RClass c in
  NativeCxxAddressSpace.addressable E -> tidy E own h -> own a = true ->
  buffer_at E t a g data xs cap h -> answers_as E P (next (client h)) t (cap - List.length xs) ->
  push_run E P own h a (RVal v) (text_of 97 (DMove v) own h a t).
Proof.
  intros E P own h c a g data xs cap v t Space T Ow H Ans. pose proof (made_settled c v) as Sv.
  assert (Match : append_at P own h a (RVal v) = Some Undefined \/
      append_at P own h a (RVal v) = append_at P own h a (RVal (made_of t v))).
  { unfold append_at. rewrite !(library_push_back P _ _ _ _ _ _ _ (view_buffer E own _ _ _ _ _ _ _ Ow H)).
    destruct (serve _ _ _ _); [right; reflexivity|].
    rewrite (library_value P _ _ _ _ Sv).
    change (X.into P kernel_layout t (RVal v) 0 (State (memory (view F own h)) (S (next (view F own h)))))
      with (X.initialize P kernel_layout t v 0 (State (memory (view F own h)) (S (next (view F own h))))).
    rewrite (machine_initialize_unranged kernel_layout P t v eq_refl). unfold made_of, X.of_option.
    unfold t. destruct (coerce kernel_layout conversion_depth (RClass c) v); [right | left]; reflexivity. }
  destruct Match as [Bad|Eq]; [left; exact Bad|].
  eapply from_push; [exact T | exact Eq | exact (move_timing E own _ _ _ _ _ _ _ _ (proj1 T) Ow H Sv)|].
  exact (push_back_move_agrees E P own Space _ _ _ _ _ _ _ _ (proj1 T) Ow H Sv Ans).
Qed.

(* The stronger conclusion than push_back_copy_any retains the exact
   run for unwinding. If growth fails, no argument is read. Otherwise
   resolve the borrowed place only when the view contains a value. *)
Lemma copy_run : forall E P own h c a g data xs cap q,
  let t := RClass c in
  NativeCxxAddressSpace.addressable E -> tidy E own h -> own a = true ->
  buffer_at E t a g data xs cap h -> answers_as E P (next (client h)) t (cap - List.length xs) ->
  (forall ds, serve P (S (next (client h))) 0 ds = serve E (S (next (client h))) 0 ds) ->
  whole own q = false ->
  push_run E P own h a (RLoc q) (text_of 96 (DCopy q) own h a t).
Proof.
  intros E P own h c a g data xs cap q t Space T Ow H Ans Same Wh. pose proof (proj1 T) as K.
  set (l := spot_at own h q). set (n := next (client h)).
  assert (Use : forall v w, (makes E t xs cap n 0 = true ->
     spot_fetch h l = Some v /\ old_spot (next (autos h)) (next (blocks h)) l /\
     proper v = true /\ copying v <> CopyMoved /\ fetch (memory (view F own h)) q = Some v /\
     match copy_gives E (S n) v w with Normal _ => converted kernel_layout t v w | Thrown _ => True end) ->
     push_run E P own h a (RLoc q) (text_of 96 (DCopy q) own h a t)).
  { intros v w Src.
    eapply from_push; [exact T | reflexivity | apply (copy_timing E own t a g data xs cap l v w h K Ow H)
      | apply (push_back_copy_agrees E P own Space t a g data xs cap l q v w h K Ow H); [|exact Ans|exact Same]].
    all: intros Mk; destruct (Src Mk) as (Fl & Old & Pv & Cm & Fq & Co);
      split; [exact Fl|]; split; [exact Old|]; split; [exact Pv|]; split; [exact Cm|];
      split; [discriminate|]; first [exact Co|exact (conj Fq Co)]. }
  destruct (makes E t xs cap n 0) eqn:Mk.
  2: { apply (Use VUnit VUnit). congruence. }
  pose proof (push_back_copy_wrong E P own t a g data xs cap q h K Ow H Ans Same Mk
    (ltac:(discriminate))) as Wrong.
  destruct (fetch (memory (view F own h)) q) as [v|] eqn:Fq.
  2: { left. exact (Wrong I 0). }
  destruct (proper v) eqn:Pv; [|left; exact (Wrong (or_introl eq_refl) 0)].
  assert (Cm : copying v = CopyMoved \/ copying v <> CopyMoved) by (destruct (copying v); auto; right; discriminate).
  destruct Cm as [Cm|Cm]; [left; exact (Wrong (or_intror (or_introl Cm)) 0)|].
  assert (Spot : spot_fetch h l = Some v /\ old_spot (next (autos h)) (next (blocks h)) l).
  { unfold l, spot_at. destruct (resolve F own h q) as [b|] eqn:R.
    - rewrite (resolve_reads own h q b R (whole_false _ _ Wh)) in Fq. exact (conj Fq (resolve_old E own _ _ _ _ K R)).
    - rewrite (resolve_none own h q R) in Fq. discriminate. }
  destruct Spot as [Fl Old]. destruct (copy_returns E (S n) v) eqn:Cr.
  - destruct (coerce kernel_layout conversion_depth t v) as [w|] eqn:C.
    + apply (Use v w). intros _. rewrite (copy_returned E (S n) v w Cr).
      exact (conj Fl (conj Old (conj Pv (conj Cm (conj eq_refl (converted_class kernel_layout c v w C)))))).
    + left. apply Wrong. right. right. split; [reflexivity|]. split; [exact Cr|reflexivity].
  - apply (Use v v). intros _. destruct (copy_thrown E (S n) v v Cr) as [e Eq]. rewrite Eq.
    exact (conj Fl (conj Old (conj Pv (conj Cm (conj eq_refl I))))).
Qed.

Lemma append_frame : forall P own h j arg d a g c xs h',
  push j arg d -> tagged own (memory (view F own h)) -> own a = true ->
  lookup a (memory (view F own h)) = Some (Cell g (VVec (RClass c) xs)) ->
  append_at P own h a arg = Some (Returned (view F own h') (RVal VUnit)) ->
  frame_result own (memory (view F own h)) (memory (view F own h')).
Proof.
  intros P own h j arg d a g c xs h' D Tags Ow L Ev. unfold append_at in Ev.
  rewrite (library_push_back P _ _ _ _ _ _ _ L) in Ev.
  destruct (serve _ _ _ _); [discriminate|].
  destruct (X.into _ _ _ _ _ _) as [[s w| | |]|] eqn:Into; try discriminate.
  rewrite (into_class_memory _ _ _ _ _ _ _ _ D Into) in Ev. cbn [memory] in Ev.
  rewrite (assign_cell_bump _ _ _ _ _ L) in Ev. refine (frame_return _ _ _ _ _ _ Ev _).
  exact (frame_update _ _ _ _ _ _ _ Tags Ow L).
Qed.

Lemma append_tagged : forall P own h j arg d a g c xs h',
  push j arg d -> tagged own (memory (view F own h)) -> own a = true ->
  lookup a (memory (view F own h)) = Some (Cell g (VVec (RClass c) xs)) ->
  append_at P own h a arg = Some (Returned (view F own h') (RVal VUnit)) ->
  tagged own (memory (view F own h')).
Proof.
  intros * D Tags Ow L Ev. exact (proj1 (append_frame _ _ _ _ _ _ _ _ _ _ _ D Tags Ow L Ev)).
Qed.

Theorem push_frame : forall i sigma j arg d p k K own h G,
  push j arg d ->
  tidy (allocator (environment i)) own h -> led i G (sigma,Running (Invoke j [RLoc p;arg] k) K (view F own h)) ->
  accounts own G -> tagged own (memory (view F own h)) -> whole own p = true -> fair own d = true ->
  framed_member i sigma (Pending j [RLoc p;arg] k K own h).
Proof.
  intros i sigma j arg d p k K own h G D T Le A Tags Wh Fair.
  set (m := Pending j [RLoc p;arg] k K own h). set (E := allocator (environment i)).
  destruct (held_cell E own h p T Wh) as [Missing|(t & g & data & xs & cap & B & Vec)].
  { apply lost_frame. exact (push_missing i _ _ _ _ _ _ D Missing). }
  pose proof (proj1 (andb_prop _ _ Wh)) as Own.
  destruct (tagged_class _ _ _ _ _ _ Tags Own (view_buffer E own _ _ _ _ _ _ _ Own B)) as [c ->].
  set (t := RClass c) in *. destruct (push_marked j arg d D) as (Mk & De & Nb).
  assert (Entry : policy (E,(sigma,invoked m)) = answers i m).
  { unfold policy, invoked, m. cbn [fst snd p_index p_args p_next p_frames p_held p_store].
    unfold join. rewrite Mk. cbn [push_mark Marks.mark_role]. rewrite Wh.
    rewrite De, Fair. reflexivity. }
  apply andb_prop in Wh as [Ow Path].
  assert (Empty : NativeCxxValue.path p = []) by (destruct (NativeCxxValue.path p); [reflexivity | discriminate Path]).
  set (P := replying (environment i) (answers i m)).
  assert (Back : forall o, append_at P own h (root p) arg = Some o ->
                   comes_back i (answers i m) j [RLoc p;arg] (view F own h) o).
  { intros o Ev. refine (deed_back i _ _ _ _ _ p _ _ Mk De (ex_intro _ t (ex_intro _ xs Vec)) _).
    unfold append_at in Ev. rewrite <- (push_current P _ _ _ _ p _ _ _ D Empty (view_buffer E own _ _ _ _ _ _ _ Ow B) Vec)
      in Ev. destruct D; exact Ev. }
  assert (Joint : joint_of (member E) m =
    Joint (text_of j d own h (root p) t BReturn) (cap - List.length xs)
      (fun h' r => option_map (fun v => (v,own,h')) (handed (root p) g data (List.length xs) r))).
  { unfold joint_of, m. cbn [p_held p_store p_index p_args]. unfold member.
    rewrite Mk, (proj1 B). cbn [push_mark Marks.mark_role].
    rewrite De, header_parts_header, Nat2Z.id, room_header. destruct D; reflexivity. }
  pose proof (header_answers i m t (cap - List.length xs) (ltac:(fold E; rewrite Joint; reflexivity))) as Ans.
  assert (Run : push_run E P own h (root p) arg (text_of j d own h (root p) t)).
  { destruct D as [q|v].
    - apply (copy_run E P own h c _ _ _ _ _ q (allocator_space _) T Ow B Ans).
      + exact (member_pol_serves E (answers i m) (next (client h)) (j_room (joint_of (member E) m))
          (S (next (client h))) (Nat.neq_succ_diag_l _) eq_refl 0).
      + apply negb_true_iff. exact Fair.
    - exact (move_run E P own h c _ _ _ _ _ v (allocator_space _) T Ow B Ans). }
  destruct Run as [Bad|(gs & ns & h' & res & Run & Safe & T' & Time & Out)].
  { apply lost_frame. fold E. rewrite Entry. exact (Back _ Bad). }
  assert (Start : bruns E (kernel_buffer E) (started_at E m) gs ns (NativeUnrBufferBound.finish h' res))
    by (unfold started_at; rewrite Joint; exact Run).
  pose proof (unchanged_grants i sigma m G Le A Nb) as Rest.
  destruct res as [r|x].
  - destruct Out as [-> Ev].
    refine (normal_frame i sigma m gs ns h' (HVal VUnit) (RVal VUnit) own h'
      Start Safe _ T' (append_frame P own h _ _ _ _ _ _ _ h' D Tags Ow
        (view_buffer E own _ _ _ _ _ _ _ Ow B) Ev) Rest (Back _ Ev)).
    fold E. rewrite Joint. reflexivity.
  - destruct Out as [Mem Ev]. refine (raised_frame i sigma m gs ns h' x Start Safe (proj2 Time) T' _ Rest (Back _ Ev)).
    cbn [m p_held]. rewrite Mem. exact (conj Tags (retains_same _)).
Qed.

Theorem push_certified : forall i sigma j arg d p k K own h G,
  push j arg d ->
  tidy (allocator (environment i)) own h -> led i G (sigma,Running (Invoke j [RLoc p;arg] k) K (view F own h)) ->
  accounts own G -> tagged own (memory (view F own h)) -> whole own p = true -> fair own d = true ->
  certified i sigma (Pending j [RLoc p;arg] k K own h).
Proof.
  intros * D T Le A Tags Wh Fair. apply frame_certificate.
  exact (push_frame _ _ _ _ _ _ _ _ _ _ _ D T Le A Tags Wh Fair).
Qed.

Theorem after_push : live_at_end -> stays -> m7 host.
Proof.
  intros Live. apply (after_reserve Live).
  - intros own args Shape. inversion Shape as [| | | |p q Wh Other| ]; subst.
    intros i sigma k K h G _ _ T Le A Tags.
    exact (push_certified i sigma _ _ _ p k K own h G (CopyArg q) T Le A Tags Wh
      (proj2 (negb_true_iff _) Other)).
  - intros own args Shape. inversion Shape as [| | | | |p v Wh]; subst.
    intros i sigma k K h G _ _ T Le A Tags.
    exact (push_certified i sigma _ _ _ p k K own h G (MoveArg v) T Le A Tags Wh eq_refl).
Qed.
