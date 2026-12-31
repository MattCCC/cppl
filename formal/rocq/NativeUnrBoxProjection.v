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
  NativeUnrSpecialBoxAssign NativeUnrSpecialGive NativeUnrBufferContracts.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Local Lemma field : forall points M fs gs A f v,
  members (lies points M) fs gs A -> plain_members fs -> field_get f fs = Some v ->
  exists w B, field_get f gs = Some w /\ lies points M v w B /\ plain_tables v /\ incl B A /\
    (copying_fields fs = CopyOk -> copying v = CopyOk).
Proof.
  intros * Fields. induction Fields as [|g x y xs ys B C Rel Rest IH];
    intros Plain At; [discriminate At|].
  destruct Plain as [Head More]. cbn [field_get] in At |- *.
  destruct (Pos.eqb f g).
  - injection At as <-. exists y,B. split; [reflexivity|]. split; [exact Rel|].
    split; [exact Head|]. split; [apply incl_appl, incl_refl|].
    cbn [copying_fields]. destruct (copying x); congruence.
  - destruct (IH More At) as (w & D & Read & Match & P & Inc & Ok).
    exists w,D. split; [exact Read|]. split; [exact Match|]. split; [exact P|].
    split; [now apply incl_appr|]. cbn [copying_fields]. destruct (copying x); [exact Ok|discriminate|discriminate].
Qed.

Local Lemma element : forall points M xs ys A,
  elements (lies points M) xs ys A -> plain_elements xs ->
  forall n v, nth_error xs n = Some v ->
  exists w B, nth_error ys n = Some w /\ lies points M v w B /\ plain_tables v /\ incl B A /\
    (copying_all xs = CopyOk -> copying v = CopyOk).
Proof.
  intros * Parts. induction Parts as [|x y xs ys B C Rel Rest IH];
    intros Plain [|n] v At; try discriminate At.
  - injection At as <-. exists y,B. split; [reflexivity|]. split; [exact Rel|].
    split; [exact (proj1 Plain)|]. split; [apply incl_appl, incl_refl|].
    cbn [copying_all]. destruct (copying x); congruence.
  - destruct (IH (proj2 Plain) n v At) as (w & D & Read & Match & P & Inc & Ok).
    exists w,D. split; [exact Read|]. split; [exact Match|]. split; [exact P|].
    split; [now apply incl_appr|]. cbn [copying_all]. destruct (copying x); [exact Ok|discriminate|discriminate].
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

Theorem nested : forall points h o A route v w B l,
  lies points (memory (blocks h)) v w B ->
  plain_tables v -> incl B A -> settled_at h l w ->
  path_get route v = Some (enc_box o) ->
  exists spot y cells, settled_at h spot y /\ incl cells A /\
    stands points (memory (blocks h)) (enc_box o) y cells /\ plain_tables (enc_box o) /\
    (copying v = CopyOk -> copying (enc_box o) = CopyOk).
Proof.
  intros points h o A. fix recur 1.
  intros [|st route] v w B l Rel Plain Sub Here Read.
  { injection Read as ->. exists l,w,B. split; [exact Here|]. split; [exact Sub|].
    split; [exact (lies_stands _ _ _ _ _ Rel)|]. exact (conj Plain (fun H => H)). }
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
    exact (recur route x y B (Slot (at_cell a)) Part (proj1 Plain)
      (fun j InB => Sub j (or_intror InB)) (settled_slot h a g y At) Read).
  - destruct st as [f| | | | | | |]; try discriminate Read.
    cbn [path_get step_get] in Read.
    destruct (field_get f fs) as [x|] eqn:At; [|discriminate Read].
    destruct (field _ _ _ _ _ _ _ Parts Plain At) as (y & C & Get & Child & Pl & Inc & Ok).
    destruct (recur route x y C (member_spot l f) Child Pl (incl_tran Inc Sub)
      (settled_member h l c gs f y Here Get) Read) as (u & a & cells & Found & I & Rep & P & Copy).
    exists u,a,cells. exact (conj Found (conj I (conj Rep (conj P (fun H => Copy (Ok H)))))).
  - destruct st as [| |n| | | | |]; try discriminate Read.
    cbn [path_get step_get] in Read.
    destruct (nth_error vs n) as [x|] eqn:At; [|discriminate Read].
    destruct (element _ _ _ _ _ Parts Plain _ _ At) as (y & C & Get & Child & Pl & Inc & Ok).
    destruct (recur route x y C (part_spot l (PIdx n)) Child Pl (incl_tran Inc Sub)
      (settled_part h l (PIdx n) _ y Here Get) Read) as (u & a & cells & Found & I & Rep & P & Copy).
    exists u,a,cells. exact (conj Found (conj I (conj Rep (conj P (fun H => Copy (Ok H)))))).
  - destruct st; try discriminate Read.
    exact (recur route x y B _ Part Plain Sub (settled_part h l PSome _ y Here eq_refl) Read).
  - destruct b,st; try discriminate Read.
    + exact (recur route x y B _ Part Plain Sub (settled_part h l PSome _ y Here eq_refl) Read).
    + exact (recur route x y B _ Part Plain Sub (settled_part h l PError _ y Here eq_refl) Read).
  - destruct st as [|j| | | | | |]; try discriminate Read.
    cbn [path_get step_get] in Read.
    destruct (Nat.eqb j i) eqn:Same; [|discriminate Read].
    exact (recur route x y B _ Part Plain Sub
      (settled_part h l (PAlt j) _ y Here ltac:(cbn [step_get]; now rewrite Same)) Read).
  - destruct st as [| | | | | |n|]; try discriminate Read.
    exact (False_rect _ (table_entry _ _ _ _ n route o Plain Read)).
Qed.

(* A copy of the selected Box is distinct from the original, even
   when the original is itself stored under another unique_ptr.  It
   supplies a real destination, with live cells, for the named assignment. *)
Definition overwrite E t l u w cells :=
  let d := newest t in let b := pushed w t in
  let c := next (client t) in let first := serve E c 0 [Object (object_type u)] in
  twp E kernel_special (call false of_any 12%positive [HLoc d; HLoc l]) b
    (fun ns z x => assigned eq b d cells (length cells) (box u) z x /\
       ns = Acquired c [Object (object_type u)] first ::
         match first with None => spelled E (S c) u | Some _ => [] end /\
       match first with
       | Some e => x = Thrown e /\ next (client z) = S c
       | None => ends_as x (gives E (S c) u u) /\
           next (client z) = NativeUnrBufferContracts.copy_clock (S c) u
       end).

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
  unfold overwrite. rewrite length_seq. apply member_called; [reflexivity|].
  exact (NativeUnrSpecialBoxAssign.box_assign_goal_holds eq E (pushed y t) _ _ _ _ _ _ _ _
    Dst Src (NativeUnrSpecialGive.distinct_spots _ _ _ _ _ Dst Src Diff)
    I Child Source Alike (seq_NoDup _ _) Nt May Plain).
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
        stands eq (memory (blocks b)) (box u) y cells /\ copied E b l u y cells.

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
    (incl_refl _) Here Read) as (l & a & cells & Slot & Inc & Stand & Plain & Whole).
  exists l,cells. split; [exact Inc|]. split.
  - eapply NativeUnrSpecialBoxAccess.dispatch; [|exact Slot|exact Stand].
    unfold s. cbn [A.born memory]. now rewrite fetch_here.
  - specialize (Whole (proj1 (payload_copy P r true))).
    destruct o as [x|]; [|discriminate Whole].
    exists x,a. split; [reflexivity|]. split; [exact Slot|]. split; [exact Stand|].
    exact (copy_then_assign _ b _ _ _ _ Names Slot Stand Whole Plain).
Qed.
