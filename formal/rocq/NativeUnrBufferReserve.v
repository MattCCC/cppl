(* A reserve uses the converted count and the room in the actual header.
   A request beyond the addressable range of a containing class is the
   existing WayReserved obligation on reachable client states. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelProgram NativeKernelSourceDispatch NativeUnrTarget NativeUnrMachine NativeUnrPlatforms
  NativeUnrHost NativeUnrEveryPlatform NativeUnrScope NativeUnrBufferMachine NativeUnrBufferSource
  NativeUnrBufferLogic NativeUnrBufferContracts NativeUnrBufferAgreement NativeUnrBufferHost
  NativeUnrBufferJoin NativeUnrKernelMembers NativeUnrBufferCalls NativeUnrBufferEndpoint
  NativeUnrBufferSteps NativeUnrBufferReturn NativeUnrBufferSize.
From CppL Require Import NativeUnrBufferClient NativeUnrBufferSimple.
From CppL Require Import NativeCxxHeapLogic NativeUnrBufferReply NativeUnrBufferIndex.
From CppL Require Import NativeCxxInteger NativeKernelFrameBuffer NativeUnrBufferEnd NativeUnrBufferFailure.
From CppL Require NativeUnrRun NativeUnrBufferBound NativeUnrSource NativeUnrLibrary.
From CppL Require Import NativeUnrBufferTags.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation F := kernel_anatomy.
Local Abbreviation marks := NativeUnrRun.kernel_marks.

Definition reserve_mark := Marks.Mark "FrameBuffer" (Marks.Method "reserve") [false].
Lemma reserve_marked : Marks.mark_at marks 95 = Some reserve_mark.
Proof. vm_compute. reflexivity. Qed.

Lemma room_header : forall t data n cap, room_of (header F t data n cap) = cap - n.
Proof.
  intros t data n cap. change (Z.to_nat (Z.of_nat cap - Z.of_nat n) = cap - n).
  rewrite Z2Nat.inj_sub by lia. rewrite !Nat2Z.id. reflexivity.
Qed.

Lemma reserve_timing : forall E t a g data xs cap r h,
  buffer_at E t a g data xs cap h -> word r -> (Z.of_nat r <= max_size E t)%Z ->
  bwp E (kernel_buffer E) (member_call F 95 true true true (at_cell a) [HVal (VSize r)]) h
    (fun ns h' res => next (client h') = S (next (client h)) /\
       match res with Normal _ => True | Thrown e => denied (next (client h)) (next (client h')) ns e end).
Proof.
  intros E t a g data xs cap r [[M c] [A n] [B m] op q] H W Within.
  eapply bwp_mono; [exact (reserve_contract E t a g data xs cap r M c A n B m op q H W)|].
  intros ns h' res. cbv zeta.
  destruct (r <=? cap); [intros (-> & _ & -> & _); split; [reflexivity|exact I]|].
  destruct (Z.ltb_spec (max_frame (object_size E t)) (Z.of_nat r)) as [Big|Ok].
  { exfalso. pose proof (max_size_frame E t). lia. }
  destruct (serve E c 0 [Slots t (object_size E t) (Z.of_nat r)]) as [e|].
  - intros (-> & -> & -> & _). split; [reflexivity|]. apply (NoStorage _ _ _ _ 0 t (object_size E t) (Z.of_nat r)).
    + right. right. left. reflexivity.
    + apply Nat.lt_succ_diag_r.
  - intros (-> & _ & -> & _). split; [reflexivity|exact I].
Qed.

Lemma reserve_current : forall i pi p n s g t xs,
  NativeCxxValue.path p = [] -> lookup (root p) (memory s) = Some (Cell g (VVec t xs)) ->
  fetch (memory s) p = Some (VVec t xs) ->
  operation_of i pi (DReserve n) p 0 s = operation_of i pi (DReserve n) (at_cell (root p)) 0 s.
Proof.
  intros i pi [a ver path] n s g t xs Wh L Vec. cbn [NativeCxxValue.path] in Wh. subst path.
  cbn [root] in L |- *. unfold fetch in Vec. cbn [root] in Vec. rewrite L in Vec.
  destruct ver as [g'|]; [|reflexivity]. cbn [current version generation] in Vec.
  destruct (Nat.eqb_spec g' g) as [->|]; [|discriminate Vec].
  cbn [operation_of X.call_method X.located]. unfold X.chain.
  destruct (read_outcome n s) as [Bad|(v & R)]; [rewrite Bad; reflexivity|rewrite R].
  unfold X.load, fetch. cbn [root at_cell]. rewrite L.
  cbn [current version generation at_cell NativeCxxValue.path contents path_get]. rewrite Nat.eqb_refl.
  destruct v; try reflexivity. unfold X.acquire, X.store, assign. cbn [root at_cell].
  destruct (serve _ _ _ _); [reflexivity|]. cbn [memory]. rewrite L.
  cbn [current version generation at_cell]. rewrite Nat.eqb_refl. reflexivity.
Qed.

Lemma reserve_missing : forall i pi p n s, fetch (memory s) p = None ->
  comes_back i pi 95 [RLoc p;n] s Undefined.
Proof.
  intros i pi p n s Miss.
  refine (meets_back i pi 95 _ (operation_of i pi (DReserve n) p) _ s Undefined
    (entered_member 95 reserve_mark _ reserve_marked) _ _).
  - change (meets_at i pi (operation_of i pi (DReserve n) p)
      (NativeUnrLibrary.call_method kernel_layout MReserve (RLoc p) [n]) s).
    apply meets_method. cbn [In]. tauto.
  - cbn [operation_of X.call_method X.located]. unfold X.chain.
    destruct (read_outcome n s) as [Bad|(v & R)]; [rewrite Bad; reflexivity|rewrite R].
    unfold X.load. rewrite Miss. reflexivity.
Qed.

Lemma reserve_input : forall i pi p n s t xs, fetch (memory s) p = Some (VVec t xs) ->
  operation_of i pi (DReserve n) p 0 s = Some Undefined \/
  exists l z, (forall d, X.read n d s = Some (Returned s (VInt l z))) /\ asks_for s n z.
Proof.
  intros i pi p n s t xs Vec. cbn [operation_of X.call_method X.located]. unfold X.chain.
  destruct (read_outcome n s) as [Bad|(v & R)].
  { left. rewrite Bad. reflexivity. }
  rewrite R. unfold X.load. rewrite Vec. destruct v; try (left; reflexivity).
  right. do 2 eexists. split; [intros d; destruct n; exact R|].
  unfold asks_for. destruct n as [v|q|q].
  - injection R as ->. eexists. reflexivity.
  - cbn [X.read] in R. unfold X.load in R. destruct (fetch (memory s) q) as [w|]; [destruct w|]; try discriminate.
    injection R as -> ->. eexists. reflexivity.
  - cbn [X.read] in R. unfold X.load in R. destruct (fetch (memory s) q) as [w|]; [destruct w|]; try discriminate.
    injection R as -> ->. eexists. reflexivity.
Qed.

Lemma header_answers : forall i m t room,
  let E := allocator (environment i) in
  j_room (joint_of (member E) m) = room ->
  answers_as E (replying (environment i) (answers i m)) (next (client (p_store m))) t room.
Proof.
  intros i m t room E <-. exact (member_pol_answers E (answers i m) _ _ _ eq_refl).
Qed.

Theorem reserve_frame : handles_frame 95.
Proof.
  intros own args Shape. inversion Shape as [| | |p n Wh| | ]; subst.
  intros i sigma k K h G Owed Fit T Le A Tags.
  set (m := Pending 95 [RLoc p;n] k K own h). set (E := allocator (environment i)).
  destruct (held_cell E own h p T Wh) as [Missing|(t & g & data & xs & cap & B & Vec)].
  { apply lost_frame. exact (reserve_missing i _ _ _ _ Missing). }
  pose proof (object_held own G p (fun a X => proj1 (A a X)) Wh) as Obj.
  apply andb_prop in Wh as [Ow Path].
  assert (Empty : NativeCxxValue.path p = []) by (destruct (NativeCxxValue.path p); [reflexivity | discriminate Path]).
  assert (Back : forall pi o, operation_of i pi (DReserve n) p 0 (view F own h) = Some o ->
                   comes_back i pi 95 [RLoc p;n] (view F own h) o).
  { intros pi o Ev. refine (deed_back i pi 95 reserve_mark [n] (DReserve n) p _ _ reserve_marked eq_refl
        (ex_intro _ t (ex_intro _ xs Vec)) Ev). }
  destruct (reserve_input i (policy (E,(sigma,invoked m))) p n _ _ _ Vec) as [Bad|(l & z & Read & Ask)].
  { apply lost_frame. apply Back. exact Bad. }
  destruct (roomy (environment i) t (convert (KU 64) z)) eqn:Room.
  2: { left. exists [], (sigma,call_site m). split; [constructor|]. right.
       exists G. split; [exact Le | exact (WayReserved _ G 95 reserve_mark p n k K _ t xs z
         reserve_marked eq_refl Obj Vec Ask Room)]. }
  assert (Within : (Z.of_nat (count_of z) <= max_size E t)%Z).
  { pose proof (proj1 (convert_word z)) as Lo. unfold count_of. rewrite Z2Nat.id by exact Lo.
    exact (roomy_within _ _ _ Fit Lo Room). }
  assert (Joint : joint_of (member E) m =
    Joint (member_call F 95 true true true (at_cell (root p)) [HVal (VSize (count_of z))] BReturn)
      (cap - List.length xs)
      (fun h' r => option_map (fun v => (v,own,h')) (handed (root p) g data (List.length xs) r))).
  { unfold joint_of, m. cbn [p_held p_store p_index p_args]. unfold member.
    rewrite reserve_marked, (proj1 B). cbn [reserve_mark Marks.mark_role].
    rewrite header_parts_header, Nat2Z.id, room_header, <- (count_read E own h n l z T (Read 0)). reflexivity. }
  pose proof (header_answers i m t (cap - List.length xs) (ltac:(fold E; rewrite Joint; reflexivity))) as Ans.
  set (P := replying (environment i) (answers i m)).
  destruct (ends_together E _ _ _ _
    (reserve_timing E _ _ _ _ _ _ _ _ B (count_word z) Within)
    (reserve_count_agrees E P own (allocator_space _) _ _ _ _ _ _ n l z h (proj1 T) Ow B Read Ans (or_intror Within)))
    as (gs & ns & h' & res & Run & Safe & (Time & Denied) & Post).
  assert (Start : bruns E (kernel_buffer E) (started_at E m) gs ns (NativeUnrBufferBound.finish h' res))
    by (unfold started_at; rewrite Joint; exact Run).
  assert (Names : forall x, own x = true -> x < next (client h')).
  { intros x X. rewrite Time. apply Nat.lt_lt_succ_r. exact (proj2 T x X). }
  pose proof (unchanged_grants i sigma m G Le A (ltac:(vm_compute; reflexivity))) as Rest.
  destruct res as [r|x].
  - destruct Post as (-> & _ & K' & Lib).
    refine (normal_frame i sigma m gs ns h' (HVal VUnit) (RVal VUnit) own h'
      Start Safe _ (conj K' Names) _ Rest _).
    + fold E. rewrite Joint. reflexivity.
    + pose proof (view_buffer E own _ _ _ _ _ _ _ Ow B) as L. specialize (Lib 0).
      rewrite (library_reserve_count P _ _ n l z 0 (Read 0)),
        (library_reserve P _ _ _ _ _ _ _ L (count_word z)) in Lib.
      destruct (serve _ _ _ _); [discriminate|]. refine (frame_return _ _ _ _ _ _ Lib _).
      exact (frame_update _ _ _ _ _ _ _ Tags Ow L).
    + apply Back. rewrite (reserve_current i _ _ _ _ _ _ _ Empty (view_buffer E own _ _ _ _ _ _ _ Ow B) Vec).
      exact (Lib 0).
  - destruct Post as (_ & K' & Mem & Lib).
    refine (raised_frame i sigma m gs ns h' x Start Safe (fun _ => Denied) (conj K' Names) _ Rest _).
    { cbn [m p_held]. rewrite Mem. exact (conj Tags (retains_same _)). }
    apply Back. rewrite (reserve_current i _ _ _ _ _ _ _ Empty (view_buffer E own _ _ _ _ _ _ _ Ow B) Vec).
    exact (Lib 0).
Qed.

Theorem reserve_certified : handles 95.
Proof.
  exact (handles_certificate 95 reserve_frame).
Qed.

Theorem after_reserve : live_at_end -> handles 96 -> handles 97 -> stays -> m7 host.
Proof. intros Live. exact (after_end Live reserve_certified). Qed.
