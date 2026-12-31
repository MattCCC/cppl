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
From CppL Require NativeUnrMachine NativeKernelCapabilityMembers NativeUnrSpecialBoxAccess.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Local Lemma field : forall points M fs gs A f v,
  members (lies points M) fs gs A -> plain_members fs -> field_get f fs = Some v ->
  exists w B, field_get f gs = Some w /\ lies points M v w B /\ plain_tables v /\ incl B A.
Proof.
  intros * Fields. induction Fields as [|g x y xs ys B C Rel Rest IH];
    intros Plain At; [discriminate At|].
  destruct Plain as [Head More]. cbn [field_get] in At |- *.
  destruct (Pos.eqb f g).
  - injection At as <-. exists y,B. split; [reflexivity|]. split; [exact Rel|].
    split; [exact Head|apply incl_appl, incl_refl].
  - destruct (IH More At) as (w & D & Read & Match & P & Inc).
    exists w,D. split; [exact Read|]. split; [exact Match|]. split; [exact P|now apply incl_appr].
Qed.

Local Lemma element : forall points M xs ys A,
  elements (lies points M) xs ys A -> plain_elements xs ->
  forall n v, nth_error xs n = Some v ->
  exists w B, nth_error ys n = Some w /\ lies points M v w B /\ plain_tables v /\ incl B A.
Proof.
  intros * Parts. induction Parts as [|x y xs ys B C Rel Rest IH];
    intros Plain [|n] v At; try discriminate At.
  - injection At as <-. exists y,B. split; [reflexivity|]. split; [exact Rel|].
    split; [exact (proj1 Plain)|apply incl_appl, incl_refl].
  - destruct (IH (proj2 Plain) n v At) as (w & D & Read & Match & P & Inc).
    exists w,D. split; [exact Read|]. split; [exact Match|]. split; [exact P|now apply incl_appr].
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
    stands points (memory (blocks h)) (enc_box o) y cells.
Proof.
  intros points h o A. fix recur 1.
  intros [|st route] v w B l Rel Plain Sub Here Read.
  { injection Read as ->. exists l,w,B. exact (conj Here (conj Sub (lies_stands _ _ _ _ _ Rel))). }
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
    exact (recur route x y B (Slot (at_cell a)) Part (proj1 Plain)
      (fun j InB => Sub j (or_intror InB)) (settled_slot h a g y At) Read).
  - destruct st as [f| | | | | | |]; try discriminate Read.
    cbn [path_get step_get] in Read.
    destruct (field_get f fs) as [x|] eqn:At; [|discriminate Read].
    destruct (field _ _ _ _ _ _ _ Parts Plain At) as (y & C & Get & Child & Pl & Inc).
    exact (recur route x y C (member_spot l f) Child Pl (incl_tran Inc Sub)
      (settled_member h l c gs f y Here Get) Read).
  - destruct st as [| |n| | | | |]; try discriminate Read.
    cbn [path_get step_get] in Read.
    destruct (nth_error vs n) as [x|] eqn:At; [|discriminate Read].
    destruct (element _ _ _ _ _ Parts Plain _ _ At) as (y & C & Get & Child & Pl & Inc).
    exact (recur route x y C (part_spot l (PIdx n)) Child Pl (incl_tran Inc Sub)
      (settled_part h l (PIdx n) _ y Here Get) Read).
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
      NativeUnrSpecialBoxAccess.matching_access E s (Place (next (client d)) None route) o b l cells eq.

Theorem after_conversion : forall E h n z P p r d,
  conversion E h n z P p r true -> blocks d = blocks z ->
  returned_boxes E h n P p r d.
Proof.
  intros E h n z P p r d Run Same. unfold returned_boxes.
  set (v := wrapped true (payload P r true)).
  set (w := wrapped true (C.acceptance_object p r true)).
  set (s := A.born v (client d)). set (b := at_source d d w).
  intros route o Read.
  destruct (proj2 Run (fun x => TReturn (HVal x)) [])
    as (es & ns & y & _ & _ & _ & u & _ & Age & _ & Rep & _).
  assert (Stored : lies eq (memory (blocks b)) v w (seq (next (blocks h)) n)).
  { rewrite (proj1 (proj2 Age)) in Rep. unfold b. cbn [at_source blocks].
    rewrite Same. exact (stands_lies _ _ _ _ _ Rep). }
  assert (Here : settled_at b (Raw (at_cell (next (client d)))) w).
  { apply raw_cell with (g := 0). apply lookup_cons_eq. }
  destruct (nested eq b o _ route _ _ _ _ Stored (proj2 (payload_copy P r true))
    (incl_refl _) Here Read) as (l & a & cells & Slot & Inc & Stand).
  exists l,cells. split; [exact Inc|]. eapply NativeUnrSpecialBoxAccess.dispatch;
    [|exact Slot|exact Stand].
  unfold s. cbn [A.born memory]. now rewrite fetch_here.
Qed.
