(* A result of scaled leaves the temporary table by moving its
   unique root owner into the returned Expression. *)
From Stdlib Require Import List Arith Bool Lia ZArith Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxSyntax NativeCxxPlatform NativeCxxMachine
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelLinearState
  NativeKernelInterface NativeKernelOrderedTable
  NativeUnrTarget NativeUnrMachine NativeUnrBufferMachine NativeUnrTableMachine
  NativeUnrTableStored NativeUnrTableSearch NativeUnrTableLogic NativeUnrTableTree NativeUnrTableCompared
  NativeUnrTableLibrary NativeUnrSpecialSource NativeUnrSpecialCode.
From CppL Require NativeCxxLogic NativeCxxHeapLogic NativeUnrTableSites NativeUnrTableEnds
  NativeUnrTableHeights NativeUnrTableSource NativeUnrSpecialValues
  NativeKernelOrderedTableRotate NativeKernelOrderedTableCopy NativeKernelOrderedTableRemovePure.
Import ListNotations.
Local Open Scope nat_scope.

Local Abbreviation actual_table := NativeUnrTableSites.natural_table.
Local Abbreviation run := NativeUnrTableSource.kernel_table.
Local Abbreviation old := NativeUnrTableEnds.with_storage.
Local Abbreviation drop := NativeCxxHeapLogic.drop.
Local Abbreviation owner_location out :=
  (Slot (NativeCxxValue.member (at_cell out) s_root)).

(* Suspend the whole range in the continuation that consumes its
   result. A prefix cannot have crossed its final return or unwind. *)
Definition suspended K x :=
  match x with
  | TRunning c F h => TRunning c (F ++ K) h
  | TUnwound e F h => TUnwound e (F ++ K) h
  | TStopped r => TStopped r
  end.

Lemma under_caller : forall E enter K x e y,
  tstep E enter x = Some (e,y) ->
  (forall r, y <> TStopped r) ->
  tstep E enter (suspended K x) = Some (e,suspended K y).
Proof.
  intros E enter K [c F h|err F h|r] e y Step Open; [destruct c| |discriminate].
  all: cbn [tstep tperform tunwind] in Step; try unfold tunwind in Step;
    repeat match type of Step with
           | context [match ?v with _ => _ end] => destruct v eqn:?
           end; try discriminate;
    unfold twrong in Step; inversion Step; subst; try (exfalso; eapply Open; reflexivity);
    cbn [suspended tstep tperform tunwind app twrong];
    repeat match goal with Eq : ?a = _ |- context [?a] => rewrite Eq end; reflexivity.
Qed.

Lemma runs_suspended : forall E enter K x es ns y, truns E enter x es ns y ->
  (forall r, y <> TStopped r) ->
  truns E enter (suspended K x) es ns (suspended K y).
Proof.
  intros * Run. induction Run as [x|x e y es ns z Step Steps IH]; intros Open; [constructor|].
  assert (Live : forall r, y <> TStopped r).
  { intros r Eq. subst y. inversion Steps; [subst; eapply Open; reflexivity|discriminate]. }
  replace (tnoted E x) with (tnoted E (suspended K x)) by (destruct x; reflexivity).
  eapply TNext; [exact (under_caller _ _ _ _ _ _ Step Live)|exact (IH Open)].
Qed.

(* The separate table header contains the same owner stored as
   the unique row of a table nested in a value. Moving that owner
   vacates the header before its destructor runs. *)
Definition delivered_at (constant : Z) root :=
  VExp (RClass C_Expression) (RClass C_CoreError) true
    (VObj C_Expression
      [(F_terms, planted (i_order T_terms) (i_key T_terms) (i_value T_terms) root);
       (F_constant, V_wide constant)]).
Definition delivered := delivered_at 0.

Definition carry_at constant r :=
  match r with
  | HLoc (Slot p) =>
      into_own NativeUnrTableSource.kernel_shape kernel_layout false
        (RUniq (RClass s_node)) (HMove (Slot (NativeCxxValue.member p s_root)))
        (fun root => TLoad (Slot p) (fun left =>
           TDelete left (TDrop (NativeCxxValue.root p) (TReturn (HVal (delivered_at constant root))))))
  | _ => TStuck Access
  end.

Definition carry := carry_at 0.
Definition returning_expression constant out h :=
  TRunning (TReturn (HLoc (Slot (at_cell out)))) [TCaller (carry_at constant)] h.
Definition returned_value := returning_expression 0.

Lemma vacate_header : forall h out u,
  lookup out (memory (blocks h)) = Some (Cell 0 (table_object u)) ->
  spot_fetch h (owner_location out) = Some (owner_of u) /\
  spot_assign false h (owner_location out) (VUniq None) =
    Some (old (update out (Cell 0 (table_object Leaf)) (memory (blocks h))) h).
Proof.
  intros [C A [B m] op j] out u Read.
  change (lookup out B = Some (Cell 0 (table_object u))) in Read.
  split.
  - cbn [spot_fetch blocks memory]. rewrite (NativeCxxHeapLogic.fetch_field _ _ _ _ _ _ Read).
    reflexivity.
  - apply NativeUnrTableHeights.slot_assigns.
    rewrite (NativeCxxHeapLogic.update_put _ _ _ _ _ Read).
    exact (NativeCxxHeapLogic.assign_field_put _ _ _ _ _ s_root (VUniq None)
      [(s_root,VUniq None)] Read eq_refl).
Qed.

Lemma move_header_at : forall E h out u constant,
  let N := update out (Cell 0 (table_object Leaf)) (memory (blocks h)) in
  let after := old (drop out N) h in
  lookup out (memory (blocks h)) = Some (Cell 0 (table_object u)) ->
  exists events, truns E kernel_special (returning_expression constant out h) events []
      (TRunning (TReturn (HVal (delivered_at constant (owner_of u)))) [] after).
Proof.
  intros * Get.
  pose proof (NativeCxxHeapLogic.lookup_update_same out (Cell 0 (table_object Leaf)) _ _ Get) as Empty.
  destruct (vacate_header h out u Get) as [Read Write].
  set (next := TRunning (TReturn (HVal (delivered_at constant (owner_of u)))) [] after).
  set (Q := fun ns y => ns = @nil note /\ y = next).
  assert (Go : reach E kernel_special (returning_expression constant out h) Q).
  { apply reach_return. cbn [carry_at].
    assert (Ready : forall o, owner_of u = VUniq o -> reach E kernel_special
      (TRunning (carry_at constant (HLoc (Slot (at_cell out)))) [] h) Q).
    { intros o Eq. rewrite Eq in Read. cbn [carry_at].
      eapply NativeUnrTableHeights.reach_into_unique_move; [exact Read|exact Write|].
      eapply reach_load; [exact (NativeCxxHeapLogic.fetch_cell _ _ _ _ Empty)|reflexivity|].
      apply reach_delete_object. cbn [parts map rev app snd delete_all owner_of].
      apply reach_delete_null. eapply reach_drop with (h' := after).
      - unfold NativeUnrTableMachine.dropped. cbn [NativeUnrTableEnds.with_storage blocks memory root at_cell].
        rewrite (NativeCxxHeapLogic.remove_cell_drop _ _ _ Empty). reflexivity.
      - apply reach_here. unfold Q,next. rewrite Eq. split; reflexivity. }
    destruct u; eapply Ready; reflexivity. }
  destruct Go as (events & ns & y & Steps & _ & -> & ->).
  exists events. exact Steps.
Qed.

Lemma move_header : forall E h out u,
  let N := update out (Cell 0 (table_object Leaf)) (memory (blocks h)) in
  let after := old (drop out N) h in
  lookup out (memory (blocks h)) = Some (Cell 0 (table_object u)) ->
  exists events, truns E kernel_special (returned_value out h) events []
      (TRunning (TReturn (HVal (delivered (owner_of u)))) [] after).
Proof. intros. exact (move_header_at E h out u 0 H). Qed.

Lemma singleton_held : forall h out u ix z,
  actual_table T_terms h out 0 u [ix] -> rows u = [(V_index ix,V_wide z)] -> fits_wide z ->
  holds_terms (memory (blocks h)) u [(ix,z)].
Proof.
  intros * (_ & _ & (_ & Nodes & _ & Heights & Balance) & (_ & _ & Fits) & _) Rows Wide.
  inversion Fits as [|? ? Fit]; subst.
  split; [exact Nodes|]. split; [exact Heights|]. split; [exact Balance|].
  split; [exact Rows|]. split.
  - exact (conj (conj Fit Wide) I).
  - constructor; constructor.
Qed.

Local Abbreviation logical ix := (VExp (RClass C_Expression) (RClass C_CoreError) true
  (enc_expression [(ix,(-1)%Z)] 0)).

Lemma expression_delivery : forall M u rs constant, holds_terms M u rs ->
  NativeUnrSpecialValues.lies eq M (VExp (RClass C_Expression) (RClass C_CoreError) true
    (enc_expression rs constant)) (delivered_at constant (owner_of u)) (NativeKernelOrderedTableCopy.preorder u).
Proof.
  intros * Hold. pose proof (holds_depth _ _ _ Hold) as Depth.
  destruct Hold as (Nodes & Heights & Balance & Rows & _).
  assert (Member : NativeUnrSpecialValues.lies eq M (VMap None (RInt (KU 32)) (RInt (KI 128)) (enc_terms rs))
      (planted None (RInt (KU 32)) (RInt (KI 128)) (owner_of u))
      (NativeKernelOrderedTableCopy.preorder u)).
  { pose proof (NativeUnrSpecialValues.LTable eq M None (RInt (KU 32)) (RInt (KI 128))
      (enc_terms rs) u [] Nodes Heights Balance ltac:(lia)) as Map.
    rewrite app_nil_r, Rows in Map. apply Map.
    clear - rs. induction rs as [|[i x] tail IH]; [constructor|].
    apply (NativeUnrSpecialValues.RMore _ _ _ _ _ _ _ [] [] []).
    - apply NativeUnrSpecialValues.LPlain. exact I.
    - apply NativeUnrSpecialValues.LPlain. exact I.
    - exact IH. }
  apply NativeUnrSpecialValues.LExpected. eapply NativeUnrSpecialValues.LObject.
  - discriminate.
  - split.
    + cbn [map fst]. constructor; [intros [Bad|[]]; discriminate|].
      constructor; [intros []|constructor].
    + split; discriminate.
  - rewrite <- (app_nil_r (NativeKernelOrderedTableCopy.preorder u)).
    apply (NativeUnrSpecialValues.MMore _ _ _ _ _ _ (NativeKernelOrderedTableCopy.preorder u) []).
    + exact Member.
    + apply (NativeUnrSpecialValues.MMore _ _ _ _ _ _ [] []).
      * apply NativeUnrSpecialValues.LPlain. exact I.
      * constructor.
Qed.

Lemma delivery_shown : forall M u ix a, holds_terms M u [(ix,(-1)%Z)] -> cells u = [a] ->
  NativeUnrSpecialValues.lies eq M (logical ix) (delivered (owner_of u)) [a].
Proof.
  intros * Hold Cells. pose proof (NativeKernelOrderedTableCopy.preorder_cells u) as Perm.
  rewrite Cells in Perm. pose proof (Permutation_length_1_inv (Permutation_sym Perm)) as Order.
  pose proof (expression_delivery M u _ 0 Hold) as Shown. now rewrite Order in Shown.
Qed.

(* A pending exception resumes after the destructor. On the other
   exit the caller sees its original return value. *)
Definition cleaning v h (result : ending hrv) :=
  match result with
  | Normal r => TRunning (TDelete v (TReturn r)) [] h
  | Thrown e => TRunning (TDelete v TResume) [TPending e] h
  end.

Lemma dropped_one : forall u a M, cells u = [a] ->
  NativeKernelOrderedTable.dropped u M = drop a M.
Proof.
  intros * Cells. rewrite NativeUnrTableEnds.dropped_swept.
  pose proof (NativeUnrTableEnds.leaving_cells u) as Perm. rewrite Cells in Perm.
  rewrite (Permutation_length_1_inv (Permutation_sym Perm)). reflexivity.
Qed.

Lemma finish_expression : forall E h u rs constant result,
  holds_terms (memory (blocks h)) u rs -> NoDup (cells u) ->
  let after := old (NativeKernelOrderedTable.dropped u (memory (blocks h))) h in
  exists events, truns E kernel_special (cleaning (delivered_at constant (owner_of u)) h result)
    events [] (lands TReturn [] after result).
Proof.
  intros * Hold ND after.
  destruct Hold as (Nodes & _ & _ & Rows & _).
  set (Q := fun ns y => ns = @nil note /\ y = lands TReturn [] after result).
  assert (Go : reach E run (cleaning (delivered_at constant (owner_of u)) h result) Q).
  { unfold Q. destruct result.
    all: cbn [cleaning]; eapply reach_step; [reflexivity|exact I|];
      apply (NativeUnrTableEnds.expression_deleted E u constant _ _ h _ Nodes ND (terms_inert _ _ _ Rows)).
    - apply reach_here. split; reflexivity.
    - apply reach_resume. apply reach_here. split; reflexivity. }
  destruct Go as (events & ns & y & Steps & Defined & -> & ->).
  exists events. apply table_run; [exact Steps|exact Defined|destruct result; exact I].
Qed.

Lemma finish_delivery : forall E h u ix a result,
  holds_terms (memory (blocks h)) u [(ix,(-1)%Z)] -> cells u = [a] ->
  let after := old (drop a (memory (blocks h))) h in
  exists events, truns E kernel_special (cleaning (delivered (owner_of u)) h result)
    events [] (lands TReturn [] after result).
Proof.
  intros * Hold Cells after.
  assert (ND : NoDup (cells u)) by (rewrite Cells; constructor; [intros []|constructor]).
  pose proof (finish_expression E h u _ 0 result Hold ND) as Clean.
  rewrite (dropped_one _ _ _ Cells) in Clean. exact Clean.
Qed.

Definition same_cells (M N : list (nat * cell)) :=
  map fst N = map fst M /\ forall a, lookup a N = lookup a M.

(* The new node and its header are the only fresh cells left by the
   range. Removing the header must keep the node and every old cell. *)
Lemma handoff_storage : forall M N out,
  NativeCxxLogic.below out M ->
  map fst N = S (S out) :: out :: map fst M ->
  (forall c, c < out -> lookup c N = lookup c M) ->
  exists row tail, same_cells M tail /\
    drop out (update out (Cell 0 (table_object Leaf)) N) = (S (S out),row) :: tail /\
    lookup (S (S out)) N = Some row.
Proof.
  intros M [|[a row] [|[b header] tail]] out Low Keys Before; try discriminate.
  cbn [map fst] in Keys. injection Keys as -> -> Spine.
  exists row,tail. split.
  - split; [exact Spine|]. intros c. destruct (Nat.lt_ge_cases c out) as [Lt|Ge].
    + specialize (Before c Lt). rewrite !NativeCxxHeapLogic.lookup_cons_ne in Before by lia. exact Before.
    + rewrite (NativeKernelOrderedTableRemovePure.absent_same _ _ _ _ Low Spine Ge).
      symmetry. exact (NativeKernelOrderedTableRemovePure.absent_same _ _ _ _ Low eq_refl Ge).
  - split; [|exact (NativeCxxHeapLogic.lookup_cons_eq _ _ _)].
    rewrite NativeUnrTableTree.update_cons_ne by lia. rewrite NativeUnrTableTree.update_cons_eq.
    cbn [NativeCxxHeapLogic.drop]. rewrite (proj2 (Nat.eqb_neq out (S (S out))) ltac:(lia)), Nat.eqb_refl. reflexivity.
Qed.

(* Re-enter with the caller's state after either constraint. No
   instruction of the destruction depends on that state or changes it. *)
Definition returned_owner E M out u ix h :=
  let v := delivered (owner_of u) in
  let a := S (S out) in
  NativeUnrSpecialValues.lies eq (memory (blocks h)) (logical ix) v [a] /\
  expression_shown (memory (blocks h)) (expression_at u 0) (enc_expression [(ix,(-1)%Z)] 0) /\
  holds_terms (memory (blocks h)) u [(ix,(-1)%Z)] /\
  (exists row tail, memory (blocks h) = (a,row) :: tail /\ same_cells M tail) /\
  forall C result, exists es final,
    truns E kernel_special (cleaning v (with_client C h) result) es [] (lands TReturn [] final result) /\
    requests es = [] /\ Forall defined es /\ client final = C /\
    autos final = autos h /\ operation final = operation h /\ asked final = asked h /\
    next (blocks final) = next (blocks h) /\ same_cells M (memory (blocks final)).

Lemma release_owner : forall E M out u ix h row tail,
  memory (blocks h) = (S (S out),row) :: tail -> same_cells M tail ->
  holds_terms (memory (blocks h)) u [(ix,(-1)%Z)] -> cells u = [S (S out)] ->
  returned_owner E M out u ix h.
Proof.
  intros * Shape Same Hold Cells. split; [exact (delivery_shown _ _ _ _ Hold Cells)|].
  split; [exists u,[(ix,(-1)%Z)],0%Z; exact (conj eq_refl (conj eq_refl Hold))|].
  split; [exact Hold|]. split; [exists row,tail; now split|]. intros C result.
  destruct (finish_delivery E (with_client C h) u ix (S (S out)) result Hold Cells)
    as (es & Steps). exists es. eexists. split; [exact Steps|].
  split; [exact (truns_questions _ _ _ _ _ _ Steps)|]. split.
  - apply (truns_defined _ _ _ _ _ _ Steps). destruct result; discriminate.
  - repeat (split; [reflexivity|]).
    cbn [NativeUnrTableEnds.with_storage with_client blocks memory].
    rewrite Shape. cbn [NativeCxxHeapLogic.drop]. rewrite Nat.eqb_refl. exact Same.
Qed.

Lemma cursor_removed : forall (M N : list (nat * cell)) out,
  map fst N = S (S out) :: S out :: out :: map fst M ->
  map fst (drop (S out) N) = S (S out) :: out :: map fst M.
Proof.
  intros M [|[a g] [|[b d] [|[e k] N]]] out Shape; try discriminate.
  cbn [map fst] in Shape. injection Shape as -> -> -> Rest.
  cbn [NativeCxxHeapLogic.drop]. rewrite (proj2 (Nat.eqb_neq _ _) (Nat.neq_succ_diag_r _)), Nat.eqb_refl.
  cbn [map fst]. now rewrite Rest.
Qed.

Definition takes_row E M out u ix h :=
  exists events after, truns E kernel_special (returned_value out h) events []
    (TRunning (TReturn (HVal (delivered (owner_of u)))) [] after) /\
    client after = client h /\ autos after = autos h /\
    operation after = operation h /\ asked after = asked h /\
    next (blocks after) = next (blocks h) /\ returned_owner E M out u ix after.

Theorem handoff : forall E M out u ix h,
  NativeCxxLogic.below out M ->
  map fst (memory (blocks h)) = S (S out) :: out :: map fst M ->
  (forall c, c < out -> lookup c (memory (blocks h)) = lookup c M) ->
  actual_table T_terms h out 0 u [ix] ->
  rows u = [(V_index ix,V_wide (-1))] -> cells u = [S (S out)] ->
  takes_row E M out u ix h.
Proof.
  intros * Low Keys Before Table Rows Cells.
  destruct (handoff_storage _ _ _ Low Keys Before) as (row & tail & Same & Shape & Read).
  pose proof (singleton_held _ _ _ _ _ Table Rows ltac:(unfold fits_wide; lia)) as Held.
  destruct Table as (_ & _ & (Header & _) & _).
  destruct (move_header E h out u Header) as [events Move].
  exists events. eexists. split; [exact Move|].
  repeat (split; [reflexivity|]).
  eapply release_owner; [exact Shape|exact Same| |exact Cells].
  eapply holds_frame; [|exact Held]. intros a At.
  rewrite Cells in At. destruct At as [<-|[]]. rewrite Read.
  cbn [NativeUnrTableEnds.with_storage memory blocks]. rewrite Shape.
  apply NativeCxxHeapLogic.lookup_cons_eq.
Qed.
