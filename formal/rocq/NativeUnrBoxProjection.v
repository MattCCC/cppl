(* Trace a logical Box place through the existing ownership relation.
   Each unique_ptr dereference goes to the very block stored in that
   relation, with its nested cells included in the original allocation. *)
From Stdlib Require Import List ZArith Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeCxxLogic NativeCxxHeapLogic NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelOpenObjects NativeUnrBufferMachine NativeUnrTableMachine NativeUnrTableLogic
  NativeUnrTableTree NativeUnrTableLibrary NativeUnrSpecialLibrary
  NativeUnrSpecialGoals NativeUnrSpecialValues NativeUnrSpecialStores
  NativeUnrSpecialCopy NativeUnrSpecialContext NativeUnrSpecialAcceptanceStorage
  NativeUnrSpecialAcceptance NativeUnrSpecialReturn NativeUnrSpecialRecovery.
From CppL Require Import NativeUnrSpecialSource NativeUnrTableNames.
From CppL Require NativeUnrMachine NativeKernelCapabilityMembers NativeUnrSpecialBoxAccess
  NativeUnrSpecialBoxAssign NativeUnrSpecialGive NativeUnrBufferContracts
  NativeUnrSpecialMove NativeUnrSpecialEffects NativeUnrSpecialCompare
  NativeUnrValueMoves NativeUnrReturnMoves.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Local Lemma field : forall points M fs gs A f v,
  members (lies points M) fs gs A -> plain_members fs -> field_get f fs = Some v ->
  exists w B, field_get f gs = Some w /\ lies points M v w B /\ plain_tables v /\ incl B A /\ (NoDup A -> NoDup B) /\
    (copying_fields fs = CopyOk -> copying v = CopyOk).
Proof.
  intros * Fields. induction Fields as [|g x y xs ys B C Rel Rest IH];
    intros Plain At; [discriminate At|].
  destruct Plain as [Head More]. cbn [field_get] in At |- *.
  destruct (Pos.eqb f g).
  - injection At as <-. exists y,B. split; [reflexivity|]. split; [exact Rel|].
    split; [exact Head|]. split; [apply incl_appl, incl_refl|].
    split; [apply NoDup_app_remove_r|].
    cbn [copying_fields]. destruct (copying x); congruence.
  - destruct (IH More At) as (w & D & Read & Match & P & Inc & Nd & Ok).
    exists w,D. split; [exact Read|]. split; [exact Match|]. split; [exact P|].
    split; [now apply incl_appr|]. split; [intro All; apply Nd; exact (NoDup_app_remove_l _ _ All)|].
    cbn [copying_fields]. destruct (copying x); [exact Ok|discriminate|discriminate].
Qed.

Local Lemma element : forall points M xs ys A,
  elements (lies points M) xs ys A -> plain_elements xs ->
  forall n v, nth_error xs n = Some v ->
  exists w B, nth_error ys n = Some w /\ lies points M v w B /\ plain_tables v /\ incl B A /\ (NoDup A -> NoDup B) /\
    (copying_all xs = CopyOk -> copying v = CopyOk).
Proof.
  intros * Parts. induction Parts as [|x y xs ys B C Rel Rest IH];
    intros Plain [|n] v At; try discriminate At.
  - injection At as <-. exists y,B. split; [reflexivity|]. split; [exact Rel|].
    split; [exact (proj1 Plain)|]. split; [apply incl_appl, incl_refl|].
    split; [apply NoDup_app_remove_r|].
    cbn [copying_all]. destruct (copying x); congruence.
  - destruct (IH (proj2 Plain) n v At) as (w & D & Read & Match & P & Inc & Nd & Ok).
    exists w,D. split; [exact Read|]. split; [exact Match|]. split; [exact P|].
    split; [now apply incl_appr|]. split; [intro All; apply Nd; exact (NoDup_app_remove_l _ _ All)|].
    cbn [copying_all]. destruct (copying x); [exact Ok|discriminate|discriminate].
Qed.

Local Lemma table_entry : forall order k z rows n route o,
  plain_tables (VMap order k z rows) ->
  path_get (PRow n :: route) (VMap order k z rows) <> Some (enc_box o).
Proof.
  intros * (_ & _ & Plain). cbn [path_get step_get].
  destruct (nth_error rows n) as [[a b]|] eqn:At; [|discriminate].
  destruct (proj1 (Forall_forall _ _) Plain _ (nth_error_In _ _ At))
    as [((u & i & First) & _) ((v & j & Second) & _)].
  cbn [fst snd] in First,Second. subst a b.
  destruct route as [|[f| | | | | | |] route]; try discriminate.
  cbn [path_get step_get VPair field_get fst snd option_map].
  destruct (Pos.eqb f s_first), (Pos.eqb f s_second); try discriminate;
    destruct route as [|[] route]; discriminate.
Qed.

Local Lemma aside_incl : forall l B A, incl B A -> aside l A -> aside l B.
Proof.
  intros l B A Inc. induction l; cbn [aside]; try exact (fun _ => I).
  - intros Outside InB. exact (Outside (Inc _ InB)).
  - exact IHl.
Qed.

(* Following an owning pointer enters a block distinct from every
   descendant of the new selection. A move at that spot cannot write
   any block the moved Box must continue to own. *)
Theorem nested : forall points h o A route v w B l,
  lies points (memory (blocks h)) v w B ->
  plain_tables v -> incl B A -> settled_at h l w ->
  path_get route v = Some (enc_box o) ->
  exists spot y cells, settled_at h spot y /\ incl cells A /\
    stands points (memory (blocks h)) (enc_box o) y cells /\ plain_tables (enc_box o) /\
    (copying v = CopyOk -> copying (enc_box o) = CopyOk) /\
    (NoDup B -> aside l B -> NoDup cells /\ aside spot cells).
Proof.
  intros points h o A. fix recur 1.
  intros [|st route] v w B l Rel Plain Sub Here Read.
  { injection Read as ->. exists l,w,B. split; [exact Here|]. split; [exact Sub|].
    split; [exact (lies_stands _ _ _ _ _ Rel)|]. exact (conj Plain (conj (fun H => H) (fun N D => conj N D))). }
  destruct Rel as [w Hollow|v Basic| |x y a g B Obj At Part|c fs gs B NB D Parts
    |t vs ws B Parts|t|t x y B Part|t e b x y B Part|x y B Part|i x y B Part
    |order k z rows tree B Nodes Ht Bal Depth Entries|p q Ref|p q Ref|p q i n Ref|p q i Ref];
    try solve [destruct st; discriminate Read].
  - destruct v; try contradiction; destruct st; discriminate Read.
  - destruct st as [f| | | | | | |]; try discriminate Read.
    cbn [path_get step_get empty_box field_get] in Read.
    destruct (Pos.eqb f F_own); [|discriminate Read].
    destruct route as [|[] route]; discriminate Read.
  - destruct st as [f| | | | | | |]; try discriminate Read.
    cbn [path_get step_get box field_get] in Read.
    destruct (Pos.eqb f F_own); [|discriminate Read].
    destruct route as [|[] route]; try discriminate Read.
    rewrite (box_copying x Obj).
    destruct (recur route x y B (Slot (at_cell a)) Part (proj1 Plain)
      (fun j InB => Sub j (or_intror InB)) (settled_slot h a g y At) Read)
      as (u & z & cells & Found & I0 & Rep & P & Copy & Safe).
    exists u,z,cells. split; [exact Found|]. split; [exact I0|]. split; [exact Rep|].
    split; [exact P|]. split; [exact Copy|]. intros Nd _.
    apply NoDup_cons_iff in Nd as [Out One]. exact (Safe One Out).
  - destruct st as [f| | | | | | |]; try discriminate Read.
    cbn [path_get step_get] in Read.
    destruct (field_get f fs) as [x|] eqn:At; [|discriminate Read].
    destruct (field _ _ _ _ _ _ _ Parts Plain At) as (y & C & Get & Child & Pl & Inc & Nd & Ok).
    destruct (recur route x y C (member_spot l f) Child Pl (incl_tran Inc Sub)
      (settled_member h l c gs f y Here Get) Read) as (u & a & cells & Found & I & Rep & P & Copy & Safe).
    exists u,a,cells. split; [exact Found|]. split; [exact I|]. split; [exact Rep|].
    split; [exact P|]. split; [exact (fun H => Copy (Ok H))|]. intros One Aside.
    apply Safe; [now apply Nd|]. rewrite member_part, aside_part. exact (aside_incl _ _ _ Inc Aside).
  - destruct st as [| |n| | | | |]; try discriminate Read.
    cbn [path_get step_get] in Read.
    destruct (nth_error vs n) as [x|] eqn:At; [|discriminate Read].
    destruct (element _ _ _ _ _ Parts Plain _ _ At) as (y & C & Get & Child & Pl & Inc & Nd & Ok).
    destruct (recur route x y C (part_spot l (PIdx n)) Child Pl (incl_tran Inc Sub)
      (settled_part h l (PIdx n) _ y Here Get) Read) as (u & a & cells & Found & I & Rep & P & Copy & Safe).
    exists u,a,cells. split; [exact Found|]. split; [exact I|]. split; [exact Rep|].
    split; [exact P|]. split; [exact (fun H => Copy (Ok H))|]. intros One Aside.
    apply Safe; [now apply Nd|]. rewrite aside_part. exact (aside_incl _ _ _ Inc Aside).
  - destruct st; try discriminate Read.
    pose proof (recur route x y B _ Part Plain Sub (settled_part h l PSome _ y Here eq_refl) Read) as Next.
    now rewrite aside_part in Next.
  - destruct b,st; try discriminate Read.
    + pose proof (recur route x y B _ Part Plain Sub (settled_part h l PSome _ y Here eq_refl) Read) as Next.
      now rewrite aside_part in Next.
    + pose proof (recur route x y B _ Part Plain Sub (settled_part h l PError _ y Here eq_refl) Read) as Next.
      now rewrite aside_part in Next.
  - destruct st as [|j| | | | | |]; try discriminate Read.
    cbn [path_get step_get] in Read.
    destruct (Nat.eqb j i) eqn:Same; [|discriminate Read].
    pose proof (recur route x y B _ Part Plain Sub
      (settled_part h l (PAlt j) _ y Here ltac:(cbn [step_get]; now rewrite Same)) Read) as Next.
    now rewrite aside_part in Next.
  - destruct st as [| | | | | |n|]; try discriminate Read.
    exact (False_rect _ (table_entry _ _ _ _ n route o Plain Read)).
Qed.

(* A copy of the selected Box is distinct from the original, even
   when the original is itself stored under another unique_ptr.  It
   supplies a real destination, with live cells, for the named assignment. *)
Definition written E h l m old o (cells : list nat) :=
  let c := next (client h) in
  twp E kernel_special (call false of_any 12%positive [HLoc l; HLoc m]) h
    (fun ns z x => assigned eq h l old (length cells) (enc_box o) z x /\
       match o with
       | Some u =>
           let first := serve E c 0 [Object (object_type u)] in
           ns = Acquired c [Object (object_type u)] first ::
             match first with None => spelled E (S c) u | Some _ => [] end /\
           match first with
           | Some e => x = Thrown e /\ next (client z) = S c
           | None => ends_as x (gives E (S c) u u) /\
               next (client z) = NativeUnrBufferContracts.copy_clock (S c) u
           end
       | None => ns = [] /\ x = Thrown InvalidBoxFailure /\ next (client z) = c
       end).
Definition overwrite E t l u w cells :=
  written E (pushed w t) (newest t) l cells (Some u) cells.

Definition copied E h l u w (cells : list nat) :=
  let c := next (client h) in let v := box u in
  twp E kernel_special (sequel (load l) (kcopy false)) h
    (fun ns t x => ns = spelled E c v /\ rested h t /\
      next (client t) = NativeUnrBufferContracts.copy_clock c v /\
      match x with
      | Normal y =>
          let fresh := seq (next (blocks h)) (length cells) in
          gives E c v v = Normal v /\ enlarged (length cells) h t /\ numbered t /\
          settled_at t l w /\ stands eq (memory (blocks t)) v y fresh /\
          overwrite E t l u y fresh
      | Thrown e => gives E c v v = Thrown e /\ restored h t
      end).

Local Lemma physical : forall M u w A,
  stands eq M (box u) w A -> exists a, w = box_at a.
Proof.
  intros * Rep. destruct w; try contradiction.
  destruct Rep as (<- & _ & _ & a & g & y & B & -> & _). now exists a.
Qed.

Theorem copy_then_assign : forall E h l u w cells,
  numbered h -> settled_at h l w -> stands eq (memory (blocks h)) (box u) w cells ->
  copying (box u) = CopyOk -> plain_tables (box u) -> copied E h l u w cells.
Proof.
  intros E h l u w cells Nu Slot Rep Ok Plain.
  assert (May : copying (box u) <> CopyMoved) by congruence.
  eapply twp_mono; [exact (copy_goal_holds eq E h l _ _ _ (proj1 Slot) Rep Nu May Plain)|].
  intros ns t x (-> & Rest & Clock & y & -> & Made).
  unfold looked. rewrite (proj1 (proj2 Slot)). split; [reflexivity|].
  split; [exact Rest|]. split; [exact Clock|].
  pose proof (NativeUnrSpecialBoxAssign.gives_case E (next (client h)) (box u) y (box u)) as Case.
  destruct (gives E (next (client h)) (box u) y) as [z|e].
  2: exact (conj Case Made).
  destruct Case as [-> Answer]. destruct Made as [More Child].
  pose proof (numbered_enlarged _ _ _ More Nu) as Nt.
  pose proof (NativeUnrSpecialBoxAssign.settled_enlarged _ _ _ _ _ Nu Slot More Rest) as Found.
  pose proof (lies_stands _ _ _ _ _ (NativeUnrSpecialBoxAssign.lies_enlarged
    _ _ _ _ _ _ _ Nu (stands_lies _ _ _ _ _ Rep) More)) as Source.
  split; [exact Answer|]. split; [exact More|]. split; [exact Nt|].
  split; [exact Found|]. split; [exact Child|].
  pose proof (settled_newest y t) as Dst. pose proof (settled_pushed y _ _ _ Found) as Src.
  pose proof (distinct_sym _ _ (newest_distinct _ _ (proj1 (proj2 (proj2 Found))))) as Diff.
  assert (Alike : alike y w).
  { destruct (physical _ _ _ _ Source) as [a ->].
    destruct (physical _ _ _ _ Child) as [b ->]. repeat split. }
  unfold overwrite, written. rewrite length_seq. apply member_called; [reflexivity|].
  exact (NativeUnrSpecialBoxAssign.box_assign_goal_holds eq E (pushed y t) _ _ _ _ _ _ _ _
    Dst Src (NativeUnrSpecialGive.distinct_spots _ _ _ _ _ Dst Src Diff)
    I Child Source Alike (seq_NoDup _ _) Nt May Plain).
Qed.

(* A move leaves precisely the empty owner in the selected slot. Its
   own members remain callable there. The transferred value, even if a
   descendant is empty, supplies the distinct source of a copy back. *)
Definition moved_box E s q h l o y A :=
  let ty := RClass C_Box in let v := enc_box o in
  NoDup A /\ aside l A /\
  NativeUnrValueMoves.by_value s q v h l y empty_box eq A ty /\
  NativeUnrReturnMoves.returned_by_name s q v h l y empty_box eq A ty /\
  twp E kernel_special (ktake l y) h (fun ns t x =>
    ns = [] /\ x = Normal y /\ settled_at t l empty_box /\ numbered t /\
    next (client t) = next (client h) /\
    stands eq (memory (blocks t)) (enc_box o) y A /\
    let b := pushed y t in
    NativeUnrSpecialBoxAccess.physical_access E b l None /\
    NativeUnrSpecialCompare.quiet_test E b (kcompare empty_box y) (Thrown InvalidBoxFailure) /\
    NativeUnrSpecialCompare.quiet_test E b
      (call false of_any 12%positive [HLoc l; HLoc l]) (Normal (HLoc l)) /\
    written E b l (newest t) [] o A).

Theorem move_then_assign : forall E s q h l o y A, numbered h -> settled_at h l y ->
  fetch (memory s) q = Some (enc_box o) ->
  stands eq (memory (blocks h)) (enc_box o) y A -> NoDup A /\ aside l A ->
  copying (enc_box o) <> CopyMoved -> plain_tables (enc_box o) ->
  moved_box E s q h l o y A.
Proof.
  intros * Nu Slot Read Rep [Unique Outside] Copy Plain.
  assert (Box : exists p, y = box_of p).
  { destruct o as [u|].
    - destruct (physical _ _ _ _ Rep) as [a ->]. eexists. reflexivity.
    - destruct y; try contradiction. destruct Rep as (<- & _ & -> & _). now exists None. }
  destruct Box as [p ->].
  assert (Shape : NativeUnrValueMoves.value_shape (RClass C_Box) (enc_box o) (box_of p))
    by (constructor; discriminate).
  split; [exact Unique|]. split; [exact Outside|]. split.
  { exact (NativeUnrValueMoves.stored_by_value _ _ _ _ _ _ _ _ _ Shape Read Slot Rep eq_refl Unique). }
  split.
  { exact (NativeUnrReturnMoves.stored_return _ _ _ _ _ _ _ _ _ Shape Read Slot Rep eq_refl Unique). }
  pose proof (stands_lies _ _ _ _ _ Rep) as Rel.
  pose proof (proj2 (proj2 (proj2 Slot))) as V.
  eapply twp_mono; [exact (NativeUnrSpecialMove.take_does E _
    (NativeUnrSpecialMove.lies_takeable _ _ _ _ _ Rel eq_refl) h l Slot)|].
  intros ns t x (-> & -> & Leave).
  change (NativeUnrSpecialEffects.leaves l empty_box h t) in Leave.
  assert (Empty : settled_at t l empty_box).
  { eapply NativeUnrSpecialEffects.leaves_settled; [exact Slot| |exact Leave].
    exists [(F_own,VUniq None)]. now split. }
  pose proof (NativeUnrSpecialEffects.leaves_numbered _ _ _ _ Leave V Nu) as Nt.
  assert (New : stands eq (memory (blocks t)) (enc_box o) (box_of p) A).
  { apply lies_stands. eapply lies_frame; [|exact Rel].
    intros a InA. exact (NativeUnrSpecialEffects.leaves_cells _ _ _ _ A a Leave V Outside InA). }
  split; [reflexivity|]. split; [reflexivity|]. split; [exact Empty|]. split; [exact Nt|].
  split; [exact (proj1 (proj2 (proj2 (NativeUnrSpecialEffects.leaves_clocks _ _ _ _ Leave))))|].
  split; [exact New|].
  set (b := pushed (box_of p) t).
  pose proof (settled_pushed (box_of p) _ _ _ Empty) as Old.
  pose proof (settled_newest (box_of p) t) as Src.
  assert (Vacant : stands eq (memory (blocks b)) empty_box empty_box [])
    by (apply lies_stands; constructor).
  split; [exact (NativeUnrSpecialBoxAccess.physical_reads E b l None Old)|]. split.
  - pose proof (NativeUnrSpecialCompare.compare_goal_holds eq E b empty_box (enc_box o)
      _ _ _ _ Vacant New ltac:(destruct o; discriminate)) as Test.
    destruct o; exact Test.
  - split.
    + apply member_called; [reflexivity|].
      exact (NativeUnrSpecialGive.self_goal_holds E b false l C_Box [(F_own,VUniq None)]
        12%positive (HLoc l) Old (or_introl (conj eq_refl eq_refl))).
    + pose proof (newest_distinct _ _ (proj1 (proj2 (proj2 Empty)))) as Diff.
      pose proof (NativeUnrSpecialBoxAssign.box_assign_goal_holds eq E b l (newest t)
        empty_box empty_box [] [(F_own,VUniq o)] _ A Old Src
        (NativeUnrSpecialGive.distinct_spots _ _ _ _ _ Old Src Diff)
        (aside_nil l) Vacant New ltac:(repeat split) (NoDup_nil _) Nt Copy Plain) as Back.
      unfold written. apply member_called; [reflexivity|]. destruct o; exact Back.
Qed.

(* Both getters use the same returned value and client name as the
   subsequent by-value transfer, including when a Box owns another Box. *)
Module A := NativeUnrMachine.
Module C := NativeKernelCapabilityMembers.
Definition returned_boxes E h n P p r d :=
  let v := wrapped true (payload P r true) in
  let w := wrapped true (C.acceptance_object p r true) in
  let s := A.born v (client d) in
  let b := at_source d d w in
  forall route o, path_get route v = Some (enc_box o) ->
    exists l cells, incl cells (seq (next (blocks h)) n) /\
      NativeUnrSpecialBoxAccess.matching_access E s (Place (next (client d)) None route) o b l cells eq /\
      exists u y, o = Some u /\ settled_at b l y /\
        stands eq (memory (blocks b)) (box u) y cells /\ copied E b l u y cells /\
        moved_box E s (Place (next (client d)) None route) b l o y cells.

(* Both the enclosing expected and the recursive children use the same
   blocks for every caller continuation of this conversion. *)
Lemma at_exit : forall E h n z P p r d,
  conversion E h n z P p r true -> blocks d = blocks z ->
  numbered d /\ stands eq (memory (blocks d)) (wrapped true (payload P r true))
    (wrapped true (C.acceptance_object p r true)) (seq (next (blocks h)) n).
Proof.
  intros * Run Same. destruct (proj2 Run (fun x => TReturn (HVal x)) [])
    as (es & ns & y & _ & _ & _ & u & _ & Age & Nu & Rep & _).
  unfold numbered in Nu |- *. rewrite (proj1 (proj2 Age)) in Nu, Rep.
  rewrite Same. exact (conj Nu Rep).
Qed.

Theorem after_conversion : forall E h n z P p r d,
  conversion E h n z P p r true -> blocks d = blocks z ->
  returned_boxes E h n P p r d.
Proof.
  intros E h n z P p r d Run Same. unfold returned_boxes.
  set (v := wrapped true (payload P r true)).
  set (w := wrapped true (C.acceptance_object p r true)).
  set (s := A.born v (client d)). set (b := at_source d d w).
  intros route o Read.
  destruct (at_exit _ _ _ _ _ _ _ _ Run Same) as [Names Heap].
  assert (Stored : lies eq (memory (blocks b)) v w (seq (next (blocks h)) n))
    by exact (stands_lies _ _ _ _ _ Heap).
  assert (Here : settled_at b (Raw (at_cell (next (client d)))) w).
  { apply raw_cell with (g := 0). apply lookup_cons_eq. }
  destruct (nested eq b o _ route _ _ _ _ Stored (proj2 (payload_copy P r true))
    (incl_refl _) Here Read) as (l & a & cells & Slot & Inc & Stand & Plain & Whole & Safe).
  assert (At : fetch (memory s) (Place (next (client d)) None route) = Some (enc_box o)).
  { unfold s. cbn [A.born memory]. now rewrite fetch_here. }
  exists l,cells. split; [exact Inc|]. split.
  - eapply NativeUnrSpecialBoxAccess.dispatch; [exact At|exact Slot|exact Stand].
  - specialize (Whole (proj1 (payload_copy P r true))).
    destruct o as [x|]; [|discriminate Whole].
    exists x,a. split; [reflexivity|]. split; [exact Slot|]. split; [exact Stand|].
    split; [exact (copy_then_assign _ b _ _ _ _ Names Slot Stand Whole Plain)|].
    exact (move_then_assign E s _ b l (Some x) a cells Names Slot At Stand
      (Safe (seq_NoDup _ _) I) ltac:(congruence) Plain).
Qed.
