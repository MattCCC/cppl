From Stdlib Require Import List ZArith Arith Bool.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxSemantics NativeKernelProgram
  NativeKernelEncoding NativeKernelLinearState NativeKernelObjects NativeKernelOrderedTable
  NativeCxxValue NativeCxxMachine NativeCxxPlatform NativeUnrTarget
  NativeUnrMachine NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform NativeUnrKernelMembers
  NativeUnrPlatforms NativeUnrScope NativeUnrAnswering NativeUnrBufferJoin NativeUnrBufferMachine
  NativeUnrTableMachine NativeUnrTablePicks NativeUnrTableProjection NativeUnrTableTree NativeUnrTableSites
  NativeUnrTableAgreement NativeUnrTableStored NativeUnrTableCompared NativeUnrTableStorage
  NativeUnrTableRouting NativeUnrTableChecking NativeUnrTableAllocation.
From CppL Require NativeCxxLogic NativeCxxHeapLogic NativeUnrTableMembers NativeUnrBufferSource NativeUnrTableCopyRun.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation field a f := (NativeCxxValue.member (at_cell a) f).
Local Abbreviation cached a g j :=
  (NativeCxxValue.member (row_at (stamped g (field a F_values_)) j) s_second).
Local Abbreviation automatic p := (Forall (fun st => st = PSome) (NativeCxxValue.path p)).

Definition shaped (r : heap) := forall p slot, In (p,slot) (headers r) ->
  Forall (fun st => st = PSome) (removelast (NativeCxxValue.path p)).

Lemma place_paths : forall p q, same_place p q = true -> NativeCxxValue.path p = NativeCxxValue.path q.
Proof.
  intros p q. unfold same_place. rewrite andb_true_iff. intros [_ Eq].
  revert Eq. generalize (NativeCxxValue.path q). generalize (NativeCxxValue.path p).
  induction l as [|a rest IH];intros [|b tail] Eq;try discriminate;[reflexivity|].
  destruct a,b;try discriminate;apply andb_true_iff in Eq;destruct Eq as [First Last];
    specialize (IH tail Last);subst tail;try reflexivity;
    first [apply Pos.eqb_eq in First|apply Nat.eqb_eq in First];now subst.
Qed.

Lemma header_path : forall r p slot, shaped r ->
  addresses r (NativeCxxValue.member p F_terms) = Some slot -> automatic p.
Proof.
  intros r p slot Shape Address. unfold addresses in Address.
  destruct (find _ _) as [[q d]|] eqn:Found;[|discriminate].
  apply find_some in Found. destruct Found as [Held Same].
  apply place_paths in Same. cbn [fst] in Same. specialize (Shape _ _ Held).
  rewrite Same in Shape. cbn [NativeCxxValue.member NativeCxxValue.path] in Shape.
  now rewrite removelast_last in Shape.
Qed.

Lemma begin_expression : forall v l p flag,
  expression l v = Some (p,flag) -> automatic l ->
  Forall (fun st => st = PSome) (removelast (NativeCxxValue.path p)).
Proof.
  fix IH 1. intros v l p flag Result Path.
  assert (Extend : automatic (extend 0 l PSome)).
  { cbn [extend NativeCxxValue.path]. apply Forall_app. split;[exact Path|repeat constructor]. }
  destruct v;try discriminate.
  - destruct fields as [|[key val] rest];[discriminate|].
    destruct val;try discriminate. cbn [expression] in Result.
    destruct (_ && _) eqn:Ok;[|discriminate].
    injection Result as <- _. cbn [NativeCxxValue.member NativeCxxValue.path].
    now rewrite removelast_last.
  - destruct o as [body|];[exact (IH body _ _ _ Result Extend)|discriminate].
  - destruct good;[exact (IH v _ _ _ Result Extend)|discriminate].
Qed.

Lemma placed_shape : forall r l t, shaped r ->
  Forall (fun st => st = PSome) (removelast (NativeCxxValue.path l)) ->
  shaped (place_tree r l t).
Proof.
  intros * Shape Path p slot [Eq|Old].
  - injection Eq as <- _. exact Path.
  - exact (Shape _ _ Old).
Qed.

Lemma begin_shape : forall r a v, shaped r -> shaped (begin_cell r a v).
Proof.
  intros r a v Shape. unfold begin_cell.
  destruct (expression (at_cell a) v) as [[p clear]|] eqn:Is.
  - pose proof (begin_expression _ _ _ _ Is (Forall_nil _)) as Path.
    unfold take_tree. destruct (outgoing r) as [t|];[|destruct clear];
      [apply placed_shape|apply placed_shape|];assumption.
  - destruct v;try exact Shape.
    + destruct (Pos.eqb _ _) eqn:Class;[|exact Shape].
      intros p slot [Eq|[Eq|[Eq|[Eq|Old]]]];try (injection Eq as <- _;constructor).
      exact (Shape _ _ Old).
    + destruct rows;[apply placed_shape;[exact Shape|constructor]|exact Shape].
Qed.

Lemma moved_headers : forall v r l, incl (headers (moved r l v)) (headers r).
Proof.
  fix IH 1. intros v r l. destruct v;try apply incl_refl.
  - destruct o as [body|];[exact (IH body _ _)|apply incl_refl].
  - destruct good;[exact (IH v _ _)|apply incl_refl].
  - cbn [moved]. unfold vacate. destruct (addresses r _) as [q|];[|apply incl_refl].
    destruct (read_table _ _) as [t|];[|apply incl_refl].
    intros entry Hit. apply filter_In in Hit. exact (proj1 Hit).
Qed.


Lemma moved_shape : forall v r l, shaped r -> shaped (moved r l v).
Proof. intros v r l Shape p slot Hit. exact (Shape _ _ (moved_headers v r l _ Hit)). Qed.

Lemma prepared_headers : forall u v t, prepare u v = Some t -> headers t = headers (fst u).
Proof.
  intros * Prepared. unfold prepare in Prepared.
  destruct (copying u v) as [[[[[E src] p] x] ds]|];[|now injection Prepared as <-].
  destruct (source_spot _ _ _ _) as [[h l]|];[|discriminate].
  unfold NativeUnrTableCopyRun.copied,NativeUnrTableCopyRun.taken in Prepared.
  repeat match type of Prepared with
  | context [match ?a with _ => _ end] => destruct a;try discriminate
  end;injection Prepared as <-;reflexivity.
Qed.

Lemma prepared_shape : forall u v t, prepare u v = Some t -> shaped (fst u) -> shaped t.
Proof.
  intros * Prepared Before. unfold shaped. now rewrite (prepared_headers _ _ _ Prepared).
Qed.

Lemma event_shape : forall r p e, shaped r -> shaped (client_event r p e).
Proof.
  intros r [E [tau raw]] e Shape. unfold client_event. cbn [snd].
  assert (End : forall a, shaped (end_cell r a)).
  { intros a q slot Hit. apply Shape with slot. apply filter_In in Hit. exact (proj1 Hit). }
  destruct raw;try exact Shape;destruct e;try exact Shape;try apply End;
    try (apply begin_shape;exact Shape);destruct b;try exact Shape;apply moved_shape;exact Shape.
Qed.

Lemma committed_shape : forall r v e w, shaped r -> shaped (commit r v e w).
Proof.
  intros r v e w Shape. unfold commit.
  destruct (A.active (fst v)) as [b [s p|E ctx j st|s p]],(snd (A.active (fst w)));
    try exact Shape.
  destruct b;[|exact (event_shape r p e Shape)].
  destruct e;try exact (event_shape _ _ _ Shape).
  destruct b;[exact (event_shape _ _ _ Shape)|exact Shape].
Qed.

Lemma shape_step : forall y e z, stepP y = Some (e,z) -> shaped (fst (fst y)) -> shaped (fst (fst z)).
Proof.
  intros [r v] e z Step Prev. unfold stepP in Step.
  destruct (select _ _) as [x|];[|discriminate].
  destruct (P.stepP x) as [[j w]|];[|discriminate].
  destruct (prepare r v) as [t|] eqn:Build;[|discriminate].
  injection Step as _ <-. cbn [fst]. unfold finish_event.
  destruct (returning_local _ _ _) as [l|].
  - intros q slot Hit. apply filter_In in Hit.
    exact (moved_shape VMoved _ l (prepared_shape _ _ _ Build Prev) q slot (proj1 Hit)).
  - exact (committed_shape _ _ _ _ (prepared_shape _ _ _ Build Prev)).
Qed.

Theorem run_shape : forall i sigma es r v,
  walk point event stepP (initial i sigma) es (r,v) -> shaped (fst r).
Proof.
  assert (Keep : forall start es z, walk point event stepP start es z ->
      shaped (fst (fst start)) -> shaped (fst (fst z))).
  { intros * Run. induction Run as [y|x e y fs z Step Tail IH];intro Prev.
    - exact Prev.
    - exact (IH (shape_step _ _ _ Step Prev)). }
  intros * Run. apply (Keep _ _ _ Run). intros p slot Hit. contradiction.
Qed.

Lemma replace_payload : forall steps, Forall (fun st => st = PSome) steps ->
  forall v old w, path_get steps v = Some old ->
  exists y, path_set steps w v = Some y /\ path_get steps y = Some w.
Proof.
  intros steps Path. induction Path as [|st tail -> _ IH];intros v old w Read.
  - exists w. now split.
  - cbn [path_get path_set] in *.
    destruct v;try discriminate.
    + destruct o as [body|];[|discriminate].
      destruct (IH _ _ w Read) as (after & SetOk & Back).
      cbn [step_get]. rewrite SetOk. eexists. split;[reflexivity|exact Back].
    + destruct good;[|discriminate].
      destruct (IH _ _ w Read) as (after & SetOk & Back).
      cbn [step_get]. rewrite SetOk. eexists. split;[reflexivity|exact Back].
Qed.

Lemma payload_view : forall M p v w, automatic p -> fetch M p = Some v ->
  exists N, assign false M p w = Some N /\ fetch N p = Some w.
Proof.
  intros M p v w Path Read. unfold assign,fetch in *.
  destruct (lookup (root p) M) as [[tag obj]|] eqn:Here;[|discriminate].
  destruct (current p (Cell tag obj)) eqn:Live;[|discriminate].
  destruct (replace_payload _ Path _ _ w Read) as (after & Wrote & Value).
  rewrite Wrote. eexists. split;[reflexivity|].
  rewrite (NativeCxxHeapLogic.lookup_update_same _ _ _ _ Here).
  cbn [generation contents]. change (current p (Cell tag after)) with (current p (Cell tag obj)).
  now rewrite Live.
Qed.

Lemma mapped_index : forall T rows g src p j w,
  map_at T rows g src p ->
  fetch (memory src) (NativeCxxValue.member (row_at (stamped g p) j) s_second) = Some w ->
  j < List.length rows.
Proof.
  intros T rows g src p j w (obj & Read & _ & Map) Hit.
  unfold fetch,NativeCxxValue.member,row_at,stamped,current in Hit.
  cbn [root version NativeCxxValue.path] in Hit. rewrite Read in Hit.
  cbn [generation contents] in Hit. rewrite Nat.eqb_refl in Hit.
  rewrite <- app_assoc, NativeCxxLogic.path_get_app,Map in Hit.
  cbn [app path_get step_get map_value] in Hit.
  apply (proj1 (nth_error_Some _ _)). intro Bad. rewrite Bad in Hit. discriminate.
Qed.

Lemma mapped_payload : forall B slot tag t entries src a g j rs x,
  table_in B slot tag t -> values_kept B t entries ->
  map_at T_values entries g src (field a F_values_) ->
  fetch (memory src) (cached a g j) = Some (enc_expression rs x) ->
  exists b te, nth_error (cells t) j = Some b /\
    fetch B (NativeCxxValue.member (NativeCxxValue.member (at_cell b) s_row) s_second) =
      Some (expression_at te x) /\ holds_terms B te rs.
Proof.
  intros * (_ & Nodes & _) [Kept _] Client Read.
  pose proof (mapped_index _ _ _ _ _ j _ Client Read) as Index.
  rewrite (shown_length _ _ _ _ Kept) in Index.
  apply (proj2 (nth_error_Some _ _)) in Index.
  destruct (nth_error (cells t) j) as [b|] eqn:Nth;[|contradiction].
  destruct (shown_reads _ _ _ _ _ _ _ _ _ _ Nodes Kept Client Nth)
    as (key & left & right & (te & seq & y & -> & -> & Held) & Here & At).
  pose proof (NativeCxxLogic.fetch_member _ _ s_second _ (enc_expression seq y) At eq_refl) as Other.
  rewrite Read in Other. injection Other as Rows ->.
  apply (f_equal NativeUnrTableCopyRun.coefficients) in Rows.
  rewrite !NativeUnrTableCopyRun.coefficients_encode in Rows.
  injection Rows as ->. exists b,te. split;[reflexivity|]. split;[|exact Held].
  exact (NativeCxxLogic.fetch_member _ _ s_second _ _ Here eq_refl).
Qed.

Definition owner r src l rows :=
  let B := memory (space r) in
  (exists slot tag t, addresses r (NativeCxxValue.member l F_terms) = Some slot /\
     table_in B slot tag t /\ holds_terms B t rows) \/
  (exists a g j slot tag t entries, l = cached a g j /\
     addresses r (field a F_values_) = Some slot /\ table_in B slot tag t /\
     values_kept B t entries /\ map_at T_values entries g src (field a F_values_)).

Lemma located_rows : forall r src l x rows ds,
  shaped r -> NativeCxxLogic.below (next (space r)) (memory (space r)) ->
  fetch (memory src) l = Some (enc_expression rows x) -> owner r src l rows ->
  rows <> [] -> ds = List.repeat (Row (i_key T_terms) (i_value T_terms)) (List.length rows) ->
  exists h at_ t, source_spot r src l x = Some (h,at_) /\
    blocks h = space r /\ next (client h) = next src /\
    spot_fetch h at_ = Some (expression_at t x) /\ holds_terms (memory (space r)) t rows /\
    NativeCxxLogic.below (next (space r)) (memory (space r)) /\
    owns_storage (enc_expression rows x) = true /\ ds = copy_needs (enc_expression rows x).
Proof.
  intros r src l x rows ds Shape Low Read Owned Present Ask.
  assert (Wants : owns_storage (enc_expression rows x) = true /\ ds = copy_needs (enc_expression rows x)).
  { rewrite expression_needs,expression_owns. split;[destruct rows;[contradiction|reflexivity]|exact Ask]. }
  destruct Owned as [(slot & tag & t & At & Table & Held)|
    (a & g & j & slot & tag & t & entries & -> & At & Table & Kept & Values)].
  - destruct (payload_view _ _ _ (expression_at t x) (header_path _ _ _ Shape At) Read)
      as (M & Project & ReadBack).
    exists (copying_from r (State M (next src))),(Auto l),t.
    split;[unfold source_spot;now rewrite At,(read_table_exact _ _ _ _ Table),Project|].
    exact (conj eq_refl (conj eq_refl (conj ReadBack (conj Held (conj Low Wants))))).
  - assert (No : addresses r (NativeCxxValue.member (cached a g j) F_terms) = None).
    { destruct (addresses r (NativeCxxValue.member (cached a g j) F_terms)) as [q|] eqn:Found;[|reflexivity].
      pose proof (header_path _ _ _ Shape Found) as Bad. inversion Bad. discriminate. }
    destruct (mapped_payload _ _ _ _ _ _ _ _ _ _ _ Table Kept Values Read)
      as (b & te & Index & Actual & Held).
    exists (copying_from r src),(NativeUnrTableMembers.mapped_spot b),te.
    split.
    + unfold source_spot. rewrite No.
      cbn [NativeCxxValue.member row_at stamped at_cell root version NativeCxxValue.path app].
      rewrite !Pos.eqb_refl. cbn [andb]. now rewrite At,(read_table_exact _ _ _ _ Table),Index.
    + exact (conj eq_refl (conj eq_refl (conj Actual (conj Held (conj Low Wants))))).
Qed.

Lemma located_donor : forall r src l x rows ds,
  shaped r -> NativeCxxLogic.below (next (space r)) (memory (space r)) ->
  fetch (memory src) l = Some (enc_expression rows x) -> owner r src l rows ->
  rows <> [] -> ds = List.repeat (Row (i_key T_terms) (i_value T_terms)) (List.length rows) ->
  donor_at r src l x ds.
Proof.
  intros * Shape Low Read Owned Present Ask.
  destruct (located_rows _ _ _ _ _ _ Shape Low Read Owned Present Ask) as (h & loc & t & Witness).
  exists h,loc,t,rows. exact Witness.
Qed.

Definition own_copy r src l x ds :=
  exists rows, fetch (memory src) l = Some (enc_expression rows x) /\
    owner r src l rows /\ rows <> [] /\
    ds = List.repeat (Row (i_key T_terms) (i_value T_terms)) (List.length rows).

Definition loaded_owners := forall i sigma, ready i ->
  forall pi es r d b s a rs u n tau q f K own h z l x ds k,
  let E := allocator (environment i) in
  let src := NativeUnrBufferMachine.view NativeUnrBufferSource.kernel_anatomy own h in
  walk point event stepP (initial i sigma) es
    (r,(A.Point (b,AtClient s (E,(tau,H.PRunning (Load q f) K own h))) a rs u,n)) ->
  fetch (memory src) q = Some z -> expression_load q z = Some (l,x) ->
  f z = Acquire ds k ->
  reaches drawing reply event count (stepping i) pi (begun i sigma) d ->
  B.observes i (E,(tau,H.PRunning (Acquire ds k) K own h)) d ->
  own_copy (fst r) src l x ds.

Theorem acquired_owner : loaded_owners -> copy_sites.
Proof.
  intros Sites i sigma Ready pi es r d b s a rs u n tau q f K own h z l x ds k E
    Run Read Value Call Past Base.
  destruct (Sites i sigma Ready pi es r d b s a rs u n tau q f K own h z l x ds k
    Run Read Value Call Past Base) as (rows & Source & Held & Present & Ask).
  exact (located_donor _ _ _ _ _ _ (run_shape _ _ _ _ _ Run)
    (proj2 (numbered_run _ _ _ _ _ Run)) Source Held Present Ask).
Qed.

Theorem from_owners : member_sites -> loaded_owners -> m7 host.
Proof.
  intros Calls Copies. exact (after_definition_calls Calls (acquired_owner Copies)).
Qed.
