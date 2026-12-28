(* Carry the physical variable table past the selected emplace,
   preserving its actual shape on the way to the next registration. *)
From Stdlib Require Import List String Bool ZArith Arith Lia Sorting.Sorted.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxSemantics
  NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelInterface NativeKernelLinearState NativeKernelOrderedTable
  NativeUnrTarget NativeUnrMachine NativeUnrLibrary NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform
  NativeUnrKernelMembers NativeUnrPlatforms NativeUnrBufferMachine NativeUnrTableStored
  NativeUnrTableMachine NativeUnrTableTree NativeUnrTableLogic NativeUnrTableSearch NativeUnrTableAgreement
  NativeUnrTableCompared NativeUnrTablePickedPolicy NativeUnrTablePickedWalk NativeUnrTableCallbacks
  NativeUnrTablePickedDivisions NativeUnrTablePickedHost NativeUnrTableProjection NativeUnrTablePicks
  NativeUnrTableBuilder NativeUnrTableBirth NativeUnrTableArguments NativeUnrTableDepth NativeUnrTableRegistration
  NativeUnrTableRegistrationInput NativeUnrTableRegistrationFlow NativeUnrTableRegistrationBound
  NativeUnrTableRegistrationClient NativeUnrTableRegistrationConstrain NativeUnrTableRegistrationTerms
  NativeUnrTableRegistrationHost NativeUnrTableRegistrationPhysical
  NativeUnrSpecialSource NativeUnrSpecialCode NativeUnrTableQuestions NativeUnrTableMembers
  NativeUnrTableInsertCalls NativeUnrTableParked NativeUnrTableSites NativeUnrTableCode NativeUnrTableTurns.
From CppL Require Linear LinearConsistency NativeKernelLinearValues NativeKernelProjectionApart
  Syntax NativeCxxLogic NativeCxxHeapLogic NativeKernelLinear NativeKernelTrees
  NativeUnrBufferAgreement NativeUnrBufferEndpoint NativeUnrBufferHost NativeUnrBufferClient
  NativeUnrBufferEvidence NativeUnrBufferJoin NativeUnrOpaque NativeUnrTableStable
  NativeUnrTableStack NativeUnrTableInsert NativeUnrTableRank NativeCxxMaps NativeUnrTableDispatch
  NativeUnrTableSource NativeKernelLinearRanges.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation host_walk := (walk NativeUnrBufferEndpoint.point event NativeUnrBufferEndpoint.stepP).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Abbreviation source i pi := (course drawing reply event count (stepping i) pi).

Local Abbreviation row_need T := ([Row (i_key T) (i_value T)]).
Local Abbreviation low_blocks h := (NativeCxxLogic.below (next (blocks h)) (memory (blocks h))).

Lemma selected_result : forall key X t ms y pre ns r d,
  picked_stop key X t ms y pre ns r d ->
  forall xs notes res time, picked_stop key X t ms y xs notes res time ->
  res = r /\ time = d.
Proof.
  intros * (-> & Res & Fin) xs notes res time (Equal & R & End).
  destruct (result_unique _ _ _ _ _ Res) as [Quiet Same].
  assert (Mark : ns = notes).
  { apply (f_equal notes_of) in Equal. rewrite !notes_of_app, !notes_of_noting,
      Quiet, (proj1 (result_unique _ _ _ _ _ R)) in Equal. exact Equal. }
  subst notes. apply app_inv_tail in Equal. subst xs. split; [symmetry; exact (Same res R)|].
  destruct Fin as [[-> F]|(ds & denial & ->)], End as [[Eq G]|(ds' & denial' & Eq')]; congruence.
Qed.

Lemma assign_outer : forall n J M p w P, root p < n ->
  Forall (fun a : nat * cell => n <= fst a) J ->
  assign false M p w = Some P -> assign false (J ++ M) p w = Some (J ++ P).
Proof.
  intros * Earlier New As. induction New as [|[a cl] J Fresh Later IH].
  - exact As.
  - cbn [app]. rewrite assign_beside; [now rewrite IH|]. cbn [fst] in Fresh. lia.
Qed.

Local Abbreviation key_by addr := (Auto (at_cell addr)).
Local Abbreviation asked_at E d := (serve E d 0 (row_need T_variables)).
Local Abbreviation given C J n B m op j :=
  (HStore C (State J n) (State B m) op j).

(* On a granted miss the real emplace takes the key from the local
   object. Its move leaves the separate index available by reference. *)
Lemma record_allocated : forall E C M n B m op j cq gq t i K J n2 k1 K1 addr idx w s u ix P,
  let kv := enc_typed w s u in
  let row := (kv,V_index ix) in
  let start := TRunning
    (row_of false T_variables (HMove (key_by addr)) [HLoc (key_by idx)] k1) K1
    (given C (J ++ M) n2 B m op j) in
  NativeUnrTableInsert.ascends E T_variables made_answer B cq gq s_table [] [] s_root None
    t [] n i TReturn K J n2 k1 K1 ->
  table_in B cq gq t -> NativeCxxLogic.below m B ->
  Forall (fun a : nat * cell => n <= fst a) J ->
  addr < n -> idx < n -> fetch M (at_cell addr) = Some kv ->
  assign false M (at_cell addr) (moved_from kv) = Some P ->
  fetch P (at_cell idx) = Some (V_index ix) -> fits_index ix ->
  exists events final t',
    truns E kernel_special start events [] (TRunning (TReturn (made_answer m)) K final) /\
    Forall defined events /\ client final = C /\ memory (autos final) = P /\
    next (blocks final) = S m /\ low_blocks final /\ table_in (memory (blocks final)) cq gq t' /\
    rows t' = insert_at i row (rows t) /\ cells t' = insert_at i m (cells t).
Proof.
  intros * Up Table Low Fresh A Idx Key Put Index Fit.
  set (h2 := given C (J ++ P) n2 B m op j).
  set (Q := fun y => exists final t',
    y = TRunning (TReturn (made_answer m)) K final /\
    client final = C /\ memory (autos final) = P /\ next (blocks final) = S m /\ low_blocks final /\
    table_in (memory (blocks final)) cq gq t' /\
    rows t' = insert_at i row (rows t) /\ cells t' = insert_at i m (cells t)).
  assert (Open : opens E NativeUnrTableSource.kernel_table T_variables start
    (fun ms y => ms = [] /\ Q y)).
  { eapply (variables_parked E made_answer B m cq gq t [] n i TReturn K J n n2 k1 K1 C M op j
       (key_by addr) (key_by idx) w s u ix h2); [exact Up|exact Table|exact Low|exact Fresh|exact A|exact Logic.I| | | |exact Fit|].
    - rewrite (NativeUnrTableInsert.fetch_outer_over _ _ _ _ _ n _ _ (key_by addr) A Fresh). exact Key.
    - cbn [spot_assign memory autos]. fold kv. rewrite (assign_outer n J M (at_cell addr) _ _ A Fresh Put). reflexivity.
    - unfold h2. rewrite (NativeUnrTableInsert.fetch_outer_over _ _ _ _ _ n _ _ (key_by idx) Idx Fresh). exact Index.
    - intros A2 h r Mem (Client & Auto & _ & Below & -> & More & _ & _ & t' & Tab & Rows & Cells).
      change (J ++ P = J ++ A2) in Mem. apply app_inv_head in Mem. subst A2.
      apply OHere. split; [reflexivity|]. exists h,t'. split; [reflexivity|].
      exact (conj Client (conj Auto (conj More (conj Below (conj Tab (conj Rows Cells)))))). }
  destruct (NativeUnrTableDispatch.open_table_transport _ _ _ _ Open) as [_ Lift].
  { intros ms y (_ & final & t' & -> & _). intro Bad. inversion Bad. }
  destruct (quiet_finish E T_variables start Q ltac:(discriminate) Lift)
    as (events & y & Steps & Defined & final & t' & -> & End).
  exists events,final,t'. exact (conj Steps (conj Defined End)).
Qed.

(* A map version belongs to the Builder cell. Versions of unrelated
   components may advance while a table keeps the same nodes. *)
Definition variable_link a C D m slot gen t :=
  table_in D slot gen t /\ NativeCxxLogic.below m D /\
  fetch C (vars a) = Some (map_value T_variables (rows t)).

(* The marked comparison supplies the two concrete values it read.
   Agreement in both directions therefore identifies a stored key,
   including when emplace returned an existing row. *)
Module ValueKeys := NativeKernelLinearValues.

Lemma encoded_key_identity : forall k l,
  ValueKeys.key_fits k -> ValueKeys.key_fits l ->
  ValueKeys.enc_key k = ValueKeys.enc_key l -> k = l.
Proof.
  intros [[w s] t] [[w' s'] t'] [_ Fit] [_ Fit'] Row.
  unfold ValueKeys.enc_key,enc_typed,enc_int in Row.
  injection Row as Width Sign Tree. apply Nat2Z.inj in Width. subst w'.
  assert (Eq : s = s') by (destruct s,s'; reflexivity || discriminate Sign).
  subst s'.
  destruct (NativeKernelTrees.tree_compares t t Fit Fit) as (p & Self & Holds).
  destruct (NativeKernelTrees.tree_compares t t' Fit Fit') as (q & Other & Same).
  assert (Terms : enc_of_term t = enc_of_term t') by (unfold enc_of_term,enc_term; now rewrite Tree).
  rewrite <- Terms, Self in Other. injection Other as <-.
  rewrite (proj1 Same (proj2 Holds eq_refl)). reflexivity.
Qed.

Definition typed_mark m :=
  match m with
  | Asked _ _ u v bit =>
      exists x y, u = Some (ValueKeys.enc_key x) /\ v = Some (ValueKeys.enc_key y) /\
        ValueKeys.key_fits x /\ ValueKeys.key_fits y /\ bit = ValueKeys.key_ltb x y
  | _ => True
  end.

Lemma walk_marks : forall E ks t M p q g c start ms out,
  picked_walk E ks t M p q g c start ms out -> Forall typed_mark ms.
Proof.
  intros * Walk. induction Walk.
  - unfold noting. apply Forall_forall. intros a InList.
    apply in_map_iff in InList as (n & <- & _). exact I.
  - constructor; [|exact IHWalk]. destruct r; [|exact I].
    match goal with H : typed_reply _ _ _ _ |- _ => exact H end.
Qed.

Lemma two_answers : forall a b x y,
  typed_mark (Asked a b (Some x) (Some y) false) ->
  typed_mark (Asked b a (Some y) (Some x) false) ->
  x = y.
Proof.
  intros * (u & v & X & Y & U & V & Before) (v' & u' & Y' & X' & V' & U' & After).
  assert (Eq : u = u') by (apply encoded_key_identity; congruence).
  assert (Eq' : v = v') by (apply encoded_key_identity; congruence).
  subst u' v'. symmetry in Before,After.
  apply ValueKeys.key_ltb_false in Before,After.
  destruct (ValueKeys.key_lt_total u v) as [Less|[->|Greater]]; congruence.
Qed.

Lemma found_key : forall ks kv t ms i a,
  descent ks (eq (Some kv)) t ms i (Some a) ->
  Forall typed_mark ms -> In kv (map fst (rows t)).
Proof.
  intros * Found. remember (Some a) as stop eqn:Here.
  induction Found; intros Marks; [discriminate| | |].
  - cbn [rows]. rewrite map_app. apply in_or_app. left.
    exact (IHFound Here (proj2 (proj1 (Forall_cons_iff _ _ _) Marks))).
  - cbn [rows]. rewrite map_app. apply in_or_app. right. right.
    apply IHFound; [exact Here|]. apply Forall_cons_iff in Marks as [_ Rest].
    exact (proj2 (proj1 (Forall_cons_iff _ _ _) Rest)).
  - cbn [rows]. rewrite map_app. apply in_or_app. right. left.
    subst x x'. apply Forall_cons_iff in Marks as [First Rest].
    apply Forall_cons_iff in Rest as [Second _].
    symmetry. exact (two_answers _ _ _ _ First Second).
Qed.

Definition key_present kv t := rows t <> [] /\ In kv (map fst (rows t)).
Lemma present_from_rows : forall kv t, In kv (map fst (rows t)) -> key_present kv t.
Proof. intros * Inside. split; [intros E; rewrite E in Inside; contradiction|exact Inside]. Qed.

Definition variable_exit E t M a addr ix kv g n start ms K D m slot gen N f r :=
  exists final t' reply stamp,
    picked_walk E (key_by addr) t M (vars a) (at_cell addr) g n start ms (lands TReturn K final reply) /\
    ends_alike t' (stamped stamp (vars a)) reply r /\
    variable_link a N (memory (blocks final)) (next (blocks final)) slot gen t' /\
    (forall value, r = Normal value -> key_present kv t') /\
    ((blocks final = State D m /\ t' = t /\ N = M /\ f = next (client final)) \/
     (exists j, next (blocks final) = S m /\ cells t' = insert_at j m (cells t) /\
       rows t' = insert_at j (kv,V_index ix) (rows t) /\
       f = next (client final) + digits (List.length (rows t)))).

Lemma record_updated : forall M a addr kv ix t i P N,
  fetch M (vars a) = Some (map_value T_variables (rows t)) ->
  a <> addr ->
  assign false M (at_cell addr) (moved_from kv) = Some P ->
  assign true P (vars a) (map_value T_variables (insert_at i (kv,V_index ix) (rows t))) = Some N ->
  fetch N (vars a) = Some (map_value T_variables (insert_at i (kv,V_index ix) (rows t))).
Proof.
  intros * Table Apart Move Commit.
  assert (Previous : fetch P (vars a) = Some (map_value T_variables (rows t))).
  { unfold fetch. change (root (vars a)) with a.
    rewrite (NativeUnrBufferEvidence.assign_spares _ _ _ _ _ a Move Apart). exact Table. }
  destruct (NativeUnrTableStable.current_map T_variables (rows t) (State P 0) (vars a) eq_refl)
    as [[g Map]|Diff]; [|contradiction].
  assert (Own : own_object (vars a)).
  { split; [reflexivity|]. constructor; [eexists; reflexivity|constructor]. }
  destruct (map_written _ _ _ _ _ Map Own (insert_at i (kv,V_index ix) (rows t))) as (Q & Store & New).
  change (memory (State P 0)) with P in Store. rewrite Commit in Store. injection Store as <-.
  exact (map_fetch _ _ _ _ _ (New 0)).
Qed.

Theorem recorded_search : forall E M n D m op j a addr idx w s u ix g slot gen t start K ms y
    pre ns res d extra N f r,
  let kv := enc_typed w s u in
  let ks := key_by addr in
  let X := eq (Some kv) in
  variable_link a M D m slot gen t ->
  NativeCxxLogic.below n M -> fetch M (at_cell addr) = Some kv -> a <> addr ->
  fetch M (at_cell idx) = Some (V_index ix) -> fits_index ix ->
  insert_stop E T_variables M n D m op j ks X slot gen t
    (HMove ks) (HLoc (key_by idx)) TReturn K ms y ->
  picked_walk E ks t M (vars a) (at_cell addr) g n start ms y ->
  picked_stop ks X t ms y pre ns res d ->
  variable_result E M a addr t kv ix g res d extra N f r ->
  wanted (notes_of ms) = extra /\
  variable_exit E t M a addr ix kv g n start ms K D m slot gen N f r.
Proof.
  intros * Input Low Key Apart Index Fit Stop Walk Which Reply.
  pose proof Input as (Table & Below & Map).
  destruct Stop as [ms i b C n2 Found _ _|ms e C n2 Failed _ _|ms i C n2 e Miss _ Serve _|
    ms i C J n2 k1 K1 Miss Serve Fresh _ _ Up].
  - assert (Hit : search_result ks X t ms (Normal (i,true))) by (exists b; exact Found).
    destruct (selected_result _ _ _ _ _ _ _ _ _ Which ms [] _ (next C)
      (conj (eq_sym (app_nil_r _)) (conj Hit (or_introl (conj eq_refl eq_refl))))) as [<- <-].
    split; [rewrite (proj1 (result_unique _ _ _ _ _ Hit)); exact (eq_sym (proj1 Reply))|].
    destruct Reply as (_ & -> & -> & ->).
    exists (given C M n2 D m op j),t,(Normal (NativeUnrTableInsertCalls.present b)),g.
    split; [exact Walk|]. split; [exact (proj1 (put_handed _ _ _ _ (descent_here _ _ _ _ _ _ Found)))|].
    split; [exact Input|]. split; [|left; repeat split].
    intros value _. apply present_from_rows.
    exact (found_key _ _ _ _ _ _ Found (walk_marks _ _ _ _ _ _ _ _ _ _ _ Walk)).
  - assert (Fail : search_result ks X t ms (Thrown e)) by exact Failed.
    destruct (selected_result _ _ _ _ _ _ _ _ _ Which ms [] _ (next C)
      (conj (eq_sym (app_nil_r _)) (conj Fail (or_introl (conj eq_refl eq_refl))))) as [<- <-].
    split; [rewrite (proj1 (result_unique _ _ _ _ _ Fail)); exact (eq_sym (proj1 Reply))|].
    destruct Reply as (_ & -> & -> & ->).
    exists (given C M n2 D m op j),t,(Thrown e),g.
    split; [exact Walk|]. split; [reflexivity|]. split; [exact Input|].
    split; [intros value Bad; discriminate|left; repeat split].
  - assert (NotFound : search_result ks X t ms (Normal (i,false))) by exact Miss.
    destruct (selected_result _ _ _ _ _ _ _ _ _ Which ms
      [Acquired (next C) (row_need T_variables) (Some e)] _ (next C)
      (conj eq_refl (conj NotFound (or_intror (ex_intro _ _ (ex_intro _ _ eq_refl)))))) as [<- <-].
    split; [rewrite notes_of_app, (proj1 (result_unique _ _ _ _ _ NotFound)); exact (eq_sym (proj1 Reply))|].
    unfold variable_result in Reply. rewrite Serve in Reply. destruct Reply as (_ & -> & -> & ->).
    exists (given (tick C) M n2 D m op j),t,(Thrown e),g.
    split; [exact Walk|]. split; [reflexivity|]. split; [exact Input|].
    split; [intros value Bad; discriminate|left; repeat split].
  - assert (NotFound : search_result ks X t ms (Normal (i,false))) by exact Miss.
    destruct (selected_result _ _ _ _ _ _ _ _ _ Which ms
      [Acquired (next C) (row_need T_variables) None] _ (next C)
      (conj eq_refl (conj NotFound (or_intror (ex_intro _ _ (ex_intro _ _ eq_refl)))))) as [<- <-].
    split; [rewrite notes_of_app, (proj1 (result_unique _ _ _ _ _ NotFound)); exact (eq_sym (proj1 Reply))|].
    unfold variable_result in Reply. rewrite Serve in Reply.
    destruct Reply as (_ & -> & -> & P & Move & Commit).
    assert (Copy : fetch P (at_cell idx) = Some (V_index ix)).
    { assert (Other : idx <> addr) by (intros ->; rewrite Key in Index; discriminate).
      unfold fetch. change (root (at_cell idx)) with idx.
      rewrite (NativeUnrBufferEvidence.assign_spares _ _ _ _ _ idx Move Other). exact Index. }
    destruct (record_allocated E (tick C) M n D m op j slot gen t i K J n2 k1 K1 addr idx w s u ix P
      Up Table Below Fresh (NativeCxxLogic.fetch_root _ _ _ _ Key Low)
      (NativeCxxLogic.fetch_root _ _ _ _ Index Low) Key Move Copy Fit)
      as (events & final & t' & Steps & Defined & Client & _ & Next & Bound & Site & Rows & Cells).
    exists final,t',(Normal (made_answer m)),(S g).
    split; [exact (finish_walk _ _ _ _ _ _ _ _ _ _ _ Walk _ _ Steps Defined)|]. split.
    + refine (proj2 (put_handed _ _ _ _ _)). rewrite Cells. apply NativeCxxMaps.nth_insert_at.
      exact (NativeUnrTableRank.descent_within _ _ _ _ _ _ Miss).
    + split.
      * split; [exact Site|]. split; [exact Bound|]. rewrite Rows.
        exact (record_updated _ _ _ _ _ _ _ _ _ Map Apart Move Commit).
      * split.
        -- intros value _. apply present_from_rows. rewrite Rows.
           apply in_map_iff. exists (kv,V_index ix). split; [reflexivity|].
           apply NativeCxxMaps.in_insert_at. now left.
        -- right. exists i. split; [exact Next|]. split; [exact Cells|]. split; [exact Rows|]. now rewrite Client.
Qed.

Theorem record_return : forall E M n D m op j a addr idx w s u ix g slot gen t start K ms y
    pre ns res d extra N f r,
  let kv := enc_typed w s u in
  let ks := key_by addr in
  let X := eq (Some kv) in
  variable_link a M D m slot gen t ->
  NativeCxxLogic.below n M -> fetch M (at_cell addr) = Some kv -> a <> addr ->
  fetch M (at_cell idx) = Some (V_index ix) -> fits_index ix ->
  insert_stop E T_variables M n D m op j ks X slot gen t
    (HMove ks) (HLoc (key_by idx)) TReturn K ms y ->
  picked_walk E ks t M (vars a) (at_cell addr) g n start ms y ->
  picked_stop ks X t ms y pre ns res d ->
  variable_result E M a addr t kv ix g res d extra N f r ->
  variable_exit E t M a addr ix kv g n start ms K D m slot gen N f r.
Proof.
  intros * Input Low Key Apart Index Fit Stop Walk Which Reply.
  exact (proj2 (recorded_search E M n D m op j a addr idx w s u ix g slot gen t start K ms y
    pre ns res d extra N f r Input Low Key Apart Index Fit Stop Walk Which Reply)).
Qed.

Lemma variable_sibling : forall a q M b v N,
  root q = a -> NativeKernelProjectionApart.divergent (NativeCxxValue.path q)
    (NativeCxxValue.path (vars a)) = true ->
  assign b M q v = Some N -> fetch N (vars a) = fetch M (vars a).
Proof.
  intros * Root Apart Put. unfold assign in Put. unfold fetch.
  change (root (vars a)) with a. rewrite <- Root.
  destruct (lookup _ M) as [cl|] eqn:Here; [|discriminate].
  destruct (current _ cl); [|discriminate].
  destruct (path_set _ _ _) as [w|] eqn:At; [|discriminate].
  injection Put as <-. rewrite (NativeCxxHeapLogic.lookup_update_same _ _ _ _ Here).
  exact (NativeKernelProjectionApart.path_write_frame _ _ _ _ At _ Apart).
Qed.

Lemma division_spares : forall E t row a M g res d ns t' N g' b f r,
  division_change E t row (divisions_field a) M g res d ns t' N g' b f r ->
  fetch N (vars a) = fetch M (vars a).
Proof.
  intros E t row a M g [[i [|]]|e] d ns t' N g' b f r Change.
  - destruct Change as (_ & _ & _ & _ & _ & -> & _). reflexivity.
  - destruct Change as (_ & _ & End). destruct (serve E d 0 (row_need T_divisions)).
    + destruct End as (_ & _ & _ & -> & _). reflexivity.
    + destruct End as (_ & _ & _ & _ & _ & Put).
      exact (variable_sibling a (divisions_field a) _ _ _ _ eq_refl eq_refl Put).
  - destruct Change as (_ & _ & _ & _ & _ & -> & _). reflexivity.
Qed.

Lemma bound_spares : forall M a g h cs n C,
  lookup a M = Some (Cell g (around h cs)) -> completed a h M n C ->
  fetch (memory C) (vars a) = fetch M (vars a).
Proof.
  intros * Here (gen & more & -> & _). unfold fetch.
  change (root (vars a)) with a. rewrite (NativeCxxHeapLogic.lookup_update_same _ _ _ _ Here), Here.
  reflexivity.
Qed.

(* A completed registration is a new starting point for both
   tables. Keep the actual client, policy, continuation and events.
   Earlier writes need never be tested for interference again. *)
Definition registration_pair i origin a pending D m slot gen vt :=
  exists plan es sigma own h k K M n r cq A B method j gq tree dt g,
    let target := (sigma,ends k K (State M n) r) in
    through_call i origin (table_reply i plan) es target /\
    client_at i (response_point (actual i) sigma own h k K r 0) target /\
    linked (Site (divisions_field a) cq A B method j) h gq tree dt g /\
    registered a tree M pending /\ variable_link a M D m slot gen vt.

Definition exit_early i origin :=
  (exists plan es sigma K s e,
     through_call i origin (table_reply i plan) es (sigma,Unwound e K s)) \/
  (exists plan es sigma K s fail own h,
     let code := report_limit fail in
     let target := (sigma,Running code K s) in
     through_call i origin (table_reply i plan) es target /\
     client_at i (at_host i sigma own h code K) target).

Definition reached_pair i origin a pending D m slot gen vt :=
  exit_early i origin \/ registration_pair i origin a pending D m slot gen vt.

Lemma thrown_before : forall i origin a pending D m slot gen vt plan es sigma K s e,
  through_call i origin (table_reply i plan) es (sigma,Unwound e K s) ->
  reached_pair i origin a pending D m slot gen vt.
Proof.
  intros * Run. left. left. exists plan,es,sigma,K,s,e. exact Run.
Qed.

Lemma use_pair : forall i origin pre base sigma own h M n K a p k r w s x y
    cq A B method j gq tree dt g pending D m slot gen vt,
  variable_link a M D m slot gen vt -> a < n ->
  division_use i origin pre base sigma own h M n K a p k r w s x y
    cq A B method j gq tree dt g pending ->
  reached_pair i origin a pending D m slot gen vt.
Proof.
  intros * (Table & Low & Vars) Bound
    (N & cmd & es & saved & Put & _ & _ & Steps & At & _ & _ & Tail).
  destruct r as [|r].
  - destruct Tail as [fail ->]. left. right.
    exists base,(pre ++ es),sigma,(division_stack n k K),(frame_at a N n (has_level 0)),fail,own,saved.
    exact (conj Steps At).
  - destruct Tail as (yes & no & rest & _ & _ & Use).
    assert (Kept : fetch N (vars a) = Some (map_value T_variables (rows vt))).
    { change (assign false M (NativeKernelLinearRanges.fuel_place a) (V_index r) = Some N) in Put.
      now rewrite (variable_sibling a (NativeKernelLinearRanges.fuel_place a) _ _ _ _ eq_refl eq_refl Put). }
    set (after := frame_at a N n (has_level (S r))).
    change (frame_at a N n (has_level (S r))) with after in Use.
    unfold division_after in Use. cbv zeta in Use.
    destruct (serve (actual i) (S (next after)) 0 (vector_copy x y)).
    { destruct Use as (events & entry & _ & _ & Run & _). eapply thrown_before. exact Run. }
    destruct (serve (actual i) (key_clock (next after)) 0 (quotient_copy w s x y)).
    { destruct Use as (events & entry & _ & _ & Run & _). eapply thrown_before. exact Run. }
    destruct Use as (before & entry & ns & res & d & result & reply & t' & dt' & L & g' &
      f & r' & u & tau & fs & trace & returned & _ & _ & _ & _ & Run & _ & _ & _ & _ &
      Change & Client & Link & Count & _).
    right. do 19 eexists.
    split; [exact Run|]. split; [exact Client|]. split; [exact Link|]. split; [exact Count|].
    split; [exact Table|]. split; [exact Low|].
    rewrite (division_spares _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Change).
    unfold quotient_in, after, frame_at. cbn [born memory next].
    rewrite !NativeCxxLogic.fetch_there; [exact Kept| |].
    all: change (root (vars a)) with a; unfold quotient_cell, arg_cell; lia.
Qed.

Lemma bound_normal : forall E f w ix ns v,
  bound_requests E f w ix ns (Normal v) -> v = accepted VUnit.
Proof.
  intros E f [|w] ix ns v Schedule.
  - destruct Schedule as [_ Equal]. now injection Equal.
  - destruct Schedule as (rest & Cost & Calls).
    destruct (serve E _ _ _) in Calls.
    { destruct Calls as [_ Bad]. discriminate. }
    destruct Calls as [[_ [err Bad]]|(low & high & _ & _ & Last)]; [discriminate|].
    destruct Last as (M & n & a & h & cs & g & p & extra & x & _ & _ & _ & _ & _ & _ & Eq & _).
    unfold constrain_result in Eq. destruct (serve E _ _ _) in Eq; [discriminate|].
    destruct (serve E _ _ _) in Eq; [discriminate|]. now injection Eq.
Qed.

Lemma insertion_pair : forall i origin pre base sigma own held M f ix a b h K index key frame t ty factors
    kind cur conversion result yes no rest cont ret op w s x y fuel cq A B method j gq tree dt pending
    D m slot gen vt stamp cs,
  variable_link a M D m slot gen vt -> a < f ->
  lookup a M = Some (Cell stamp (around h cs)) ->
  insertion_response i origin pre base sigma own held M f ix a b h K index key frame t ty factors
    kind cur conversion result yes no rest cont ret op w s x y fuel cq A B method j gq tree dt pending ->
  reached_pair i origin a pending D m slot gen vt.
Proof.
  intros * (Table & Low & Vars) Bound Builder
    (es & entry & ns & tau & cl & _ & _ & _ & _ & _ & Run).
  unfold single_result in Run.
  destruct (serve (actual i) (S (S f)) 0 (row_need T_terms)).
  { destruct Run as (_ & Path & _). eapply thrown_before. exact Path. }
  destruct Run as (_ & _ & _ & _ & _ & _ & Call & _).
  destruct Call as (k & ev & at_start & trace & rho & H & d & reply & held_cell &
    _ & _ & _ & _ & Change & _ & _ & Path & _ & _ & Charge & _ & Exit).
  destruct reply as [value|err].
  2: { eapply thrown_before. exact Path. }
  pose proof (bound_normal _ _ _ _ _ _ Charge) as Accepted.
  destruct Exit as (more & saved & _ & [(_ & _ & _ & _ & Started)|(e & Invalid & _)]); [|rewrite Accepted in Invalid; discriminate].
  destruct Started as (old & nextk & requests0 & current & st & _ & _ & _ & _ & _ & _ & _ & _ & Run).
  assert (Previous : lookup a ((f,Cell 1 (enc_expression [(ix,1%Z)] 0)) :: M) =
    Some (Cell stamp (around h cs))).
  { rewrite NativeCxxHeapLogic.lookup_cons_ne; [exact Builder|lia]. }
  pose proof (bound_spares _ _ _ _ _ _ _ Previous Change) as Same.
  destruct Change as (_ & _ & _ & Time).
  cbn [next] in Time. cbn [memory] in Same.
  rewrite NativeCxxLogic.fetch_there in Same by exact (Nat.lt_neq _ _ Bound).
  eapply use_pair; [ | |exact Run].
  - split; [exact Table|]. split; [exact Low|].
    rewrite NativeCxxLogic.fetch_there; [now rewrite Same|change (a <> S d); lia].
  - change (a < selector_clock (S d) op). unfold selector_clock. destruct op; lia.
Qed.

(* The same selected walk reaches the return of variables_.emplace.
   Its actual node storage, including rotations on a miss, is the
   variable-table witness at the division return. *)
Definition carried i origin a pending C D m action part slot gen t resume stack
    addr idx w s u ix :=
  let kv := enc_typed w s u in
  let ks := key_by addr in
  exists M n g ms final t' reply stamp plan trace sigma own h k K N f r,
    let target := (sigma,ends k K (State N f) r) in
    let entry := given (State C n) M n D m action part in
    let start := TRunning (TCall false T_variables 137
      [HLoc (Slot (at_cell slot));HMove ks;HLoc (key_by idx)] resume) stack entry in
    let after := memory (blocks final) in
    let next_block := next (blocks final) in
    through_call i origin (table_reply i plan) trace target /\
    client_at i (response_point (actual i) sigma own h k K r 0) target /\
    picked_walk (actual i) ks t M (vars a) (at_cell addr) g n start ms
      (lands TReturn (TCaller resume :: stack) final reply) /\
    ends_alike t' (stamped stamp (vars a)) reply r /\
    variable_link a N after next_block slot gen t' /\ registered a t' N 0 /\
    ((blocks final = State D m /\ t' = t /\ N = M /\ f = next (client final)) \/
     (exists j, next_block = S m /\ cells t' = insert_at j m (cells t) /\
       rows t' = insert_at j (kv,V_index ix) (rows t) /\
       f = next (client final) + digits (List.length (rows t)))) /\
    match r with
    | Normal _ => rows t' <> [] /\ reached_pair i origin a pending after next_block slot gen t'
    | Thrown _ => exit_early i origin
    end.

Lemma carry_copy : forall i origin pre base sigma own held M b K a idx addr frame t ty factors
    kind cur conversion result yes no rest cont ret ix w s op x y fuel
    cq A B method j gq tree dt pending C D m action part slot gen vt resume stack,
  let u := Syntax.Prim op w s [x;y] in
  variable_link a M D m slot gen vt ->
  NativeCxxLogic.below b M -> fetch M (at_cell addr) = Some (enc_typed w s u) ->
  fetch M (at_cell idx) = Some (V_index ix) -> fits_index ix ->
  physical_copy i origin pre base sigma own held M b K a idx addr frame t ty factors
    kind cur conversion result yes no rest cont ret ix w s op x y fuel
    cq A B method j gq tree dt pending C D m action part slot gen vt resume stack ->
  carried i origin a pending C D m action part slot gen vt resume stack addr idx w s u ix.
Proof.
  intros * (Table & Below & Map) Low Key Index Fit Copy.
  destruct Copy as (_ & stamp & layout & cs & Builder & g & ms & y0 & earlier & notes & res & d &
    policy & qs & last & extra & N & f & r & trace & tau & saved &
    Stop & Walk & Split & Result & Done & _ & _ & _ & _ & _ & _ & _ & Reply & _ & _ &
    Credit & _ & _ & Path & Seen & Exit).
  set (L := (b,Cell 0 (enc_of_term u)) :: M).
  assert (Before : NativeCxxLogic.below (S b) L).
  { unfold L. apply NativeCxxLogic.below_cons.
    - eapply NativeCxxLogic.below_later; [exact Low|lia].
    - apply Nat.lt_succ_diag_r. }
  assert (Terms : variable_link a L D m slot gen vt).
  { split; [exact Table|]. split; [exact Below|]. unfold L.
    rewrite NativeCxxLogic.fetch_there; [exact Map|exact (Nat.lt_neq _ _ (Low _ _ Builder))]. }
  assert (Other : a <> addr).
  { intros ->. rewrite (NativeCxxHeapLogic.fetch_cell _ _ _ _ Builder) in Key. discriminate. }
  assert (Key' : fetch L (at_cell addr) = Some (enc_typed w s u)).
  { unfold L. rewrite NativeCxxLogic.fetch_there;
      [exact Key|exact (Nat.lt_neq _ _ (NativeCxxLogic.fetch_root _ _ _ _ Key Low))]. }
  assert (Index' : fetch L (at_cell idx) = Some (V_index ix)).
  { unfold L. rewrite NativeCxxLogic.fetch_there;
      [exact Index|exact (Nat.lt_neq _ _ (NativeCxxLogic.fetch_root _ _ _ _ Index Low))]. }
  destruct (record_return _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Terms Before Key' Other Index' Fit Stop Walk (conj Split (conj Result Done)) Reply)
    as (final & t' & answer & version & Steps & End & Link & Nonempty & More).
  do 18 eexists. split; [exact Path|]. split; [exact Seen|]. split; [exact Steps|].
  split; [exact End|]. split; [exact Link|]. split; [exact (Credit _ (proj2 (proj2 Link)))|].
  split; [exact More|]. destruct r as [v|e].
  - split; [exact (proj1 (Nonempty v eq_refl))|]. destruct Exit as (stamp' & layout' & New & Call).
    pose proof (running_below _ _ _ _ _ _ _ _ Seen) as Bound.
    eapply insertion_pair; [exact Link|exact (Bound _ _ New)|exact New|exact Call].
  - left. do 6 eexists. exact Path.
Qed.

Definition registration_end i origin a pending C D m action part slot gen t resume stack
    addr idx w s u ix :=
  exit_early i origin \/
  carried i origin a pending C D m action part slot gen t resume stack addr idx w s u ix.

Lemma carry_response : forall i origin pre base sigma own h M n K a idx addr frame t ty factors
    kind cur conversion result yes no rest cont ret ix w s op x y fuel
    cq A B method j gq tree dt pending C D m action part slot gen vt resume stack xs,
  let u := Syntax.Prim op w s [x;y] in
  variable_link a M D m slot gen vt ->
  (exists fields, fetch M (at_cell a) = Some (VObj C_Builder fields)) ->
  fetch M (at_cell addr) = Some (enc_typed w s u) ->
  fetch M (at_cell idx) = Some (V_index ix) -> fits_index ix ->
  registration_response i origin pre base sigma own h M n K a idx addr frame t ty factors
    kind cur conversion result yes no rest cont ret ix w s op x y fuel
    cq A B method j gq tree dt pending C D m action part slot gen vt resume stack xs ->
  registration_end i origin a pending C D m action part slot gen vt resume stack addr idx w s u ix.
Proof.
  intros * (Table & Below & Map) [fields Old] Key Index Fit Response.
  unfold registration_response in Response. cbv zeta in Response. fold u in Response.
  destruct (registration_result i n xs u) as [[f [r|err]] cost].
  2: { destruct Response as (es & N & entry & g & _ & _ & Through & _).
       left. left. do 6 eexists. exact Through. }
  destruct Response as (es & N & entry & g & _ & _ & _ & _ & _ &
    fs & saved & _ & _ & Path & Ready & _ & _ & Tail).
  unfold granted in Path, Ready, Tail.
  destruct (serve (actual i) f 0 (term_cost u)) as [err|].
  { left. left. do 6 eexists. exact Path. }
  destruct Tail as [Append Copy].
  destruct (registered_variables _ _ _ _ Append) as [Keep Outside].
  assert (Other : root (at_cell addr) <> a) by (change (addr <> a); intros ->; rewrite Old in Key; discriminate).
  assert (I : root (at_cell idx) <> a) by (change (idx <> a); intros ->; rewrite Old in Index; discriminate).
  right. eapply carry_copy; [ | | | |exact Fit|exact Copy].
  - exact (conj Table (conj Below (eq_trans Keep Map))).
  - exact (running_below _ _ _ _ _ _ _ _ Ready).
  - now rewrite (Outside _ Other).
  - now rewrite (Outside _ I).
Qed.

(* Begin the next interval at the preceding division return.
   An intervening map change now needs an actual new write, after
   both updates just witnessed. Even an interrupted count requires
   more consumed divisions than rows in the physical variable map. *)
Theorem next_pair : forall i origin a pending D m slot_id root_id vars_tree,
  owed i -> registration_pair i origin a pending D m slot_id root_id vars_tree ->
  exists plan history rho owned old resume frames P b previous cq A B method j gq tree dt gen,
    let begin := (rho,ends resume frames (State P b) previous) in
    through_call i origin (table_reply i plan) history begin /\
    client_at i (response_point (actual i) rho owned old resume frames previous 0) begin /\
    linked (Site (divisions_field a) cq A B method j) old gq tree dt gen /\
    registered a tree P pending /\ variable_link a P D m slot_id root_id vars_tree /\
    forall base pre sigma own h M n K addr idx frame t ty factors
        kind cur conversion result yes no rest cont ret ix w s op x y factor ds L G fuel St
        C action part reply_cont calls,
    let index := at_cell idx in let key := at_cell addr in
    let tail := SSeq (division_selection conversion result yes no) rest in
    let follow := variable_tail kind cur tail cont in
    let k := fun _ : rv => after_register a index key frame t ty factors kind cur follow ret in
    let c := register_code a index key frame t ty factors k in
    let reached := (sigma,Running c K (State M n)) in
    let at_site := at_host i sigma own h c K in
    let u := Syntax.Prim op w s [x;y] in
    source i (table_reply i base) begin pre reached -> client_at i at_site reached ->
    NativeKernelLinear.builder_at M a ds L G fuel St ->
    fetch M key = Some (enc_typed w s u) -> fetch M index = Some (V_index ix) -> fits_index ix ->
    fetch M ty = Some (type_value w s) -> root ty <> a -> root ty <> addr ->
    fetch M factors = Some (VVec (RClass C_Term) [factor]) -> root factors <> a -> root factors <> addr ->
    Syntax.int_ty_ok w s = true -> NativeKernelTrees.term_fits x -> NativeKernelTrees.term_fits y ->
    (op = Syntax.OQuot \/ op = Syntax.ORem) ->
    (fetch M (vars a) <> Some (map_value T_variables (rows vars_tree)) /\
     NativeUnrTableStable.damaging i (table_reply i base) begin pre reached
       T_variables (rows vars_tree) (vars a)) \/
    (fetch M (divisions_field a) <> Some (map_value T_divisions (rows tree)) /\
     NativeUnrTableStable.damaging i (table_reply i base) begin pre reached
       T_divisions (rows tree) (divisions_field a)) \/
    (List.length (rows vars_tree) <= List.length (Linear.svars St) /\
     List.length (Linear.svars St) < List.length (rows tree) + pending /\
     interrupts i (table_reply i base) begin pre reached a tree pending) \/
    exists xs, List.length xs = List.length (Linear.svars St) /\
      variable_link a M D m slot_id root_id vars_tree /\
      registration_response i begin pre base sigma own h M n K a idx addr frame t ty factors
        kind cur conversion result yes no rest cont ret ix w s op x y fuel
        cq A B method j gq tree dt pending C D m action part slot_id root_id vars_tree reply_cont calls xs /\
      variable_attempt i begin pre at_site a C D m action part slot_id root_id vars_tree
        reply_cont calls addr idx w s u ix /\
      registration_end i begin a pending C D m action part slot_id root_id vars_tree
        reply_cont calls addr idx w s u ix.
Proof.
  intros * Ow (plan & history & rho & owned & old & resume & frames & P & b & previous &
    cq & A & B & method & j & gq & tree & dt & gen & Through & At & Link & Count & Input).
  exists plan,history,rho,owned,old,resume,frames,P,b,previous,cq,A,B,method,j,gq,tree,dt,gen.
  intros begin. split; [exact Through|]. split; [exact At|]. split; [exact Link|].
  split; [exact Count|]. split; [exact Input|].
  intros * Steps Seen Builder Read Index Fit Ty Apart TKey Factors Other FKey OK X Y Ops.
  destruct Input as (Table & Below & Old).
  destruct (NativeUnrTableStable.current_map T_variables (rows vars_tree) (State M n) (vars a) eq_refl)
    as [[stamp Here]|Changed].
  2: { left. split; [exact Changed|].
    destruct (NativeUnrTableStable.current_map T_variables (rows vars_tree) (State P b) (vars a) eq_refl)
      as [[g Before]|Bad]; [|contradiction].
    pose proof (projected_view _ _ _ _ _ _ _ _ _ At) as View.
    destruct At as ((_ & Visible) & (H & Lead & _) & _).
    assert (Tidy : NativeUnrBufferHost.tidy (actual i) owned old).
    { destruct previous; cbn [response_point ends snd turn_number done] in Visible;
        inversion Visible; assumption. }
    assert (Bound : a < count begin).
    { pose proof (NativeCxxLogic.fetch_root _ _ _ _ Old (caller_below _ _ _ _ _ Tidy View)) as Older.
      destruct previous; exact Older. }
    refine (NativeUnrTableStable.damage_course _ _ _ _ _ Steps _ _ _ _ _ (State M n)
      ltac:(destruct previous; reflexivity) eq_refl Before eq_refl Bound _ Changed).
    intro End.
    destruct (NativeUnrTableStable.retired_along _ _ _ _ _ Steps _ a Ow Lead (or_introl End)) as [_ Gone].
    destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Builder) as [fields Get].
    apply Gone. unfold fetch in Get. change (root (at_cell a)) with a in Get.
    destruct (lookup a M) eqn:Found; [|discriminate].
    exact (in_map fst _ _ (NativeUnrBufferAgreement.lookup_in _ _ _ Found)). }
  right. pose proof (map_fetch _ _ _ _ _ Here) as Vars.
  destruct (registration_physical i base rho owned old resume frames P b previous pre
    sigma own h M n K a idx addr frame t ty factors kind cur conversion result yes no rest cont ret
    ix w s op x y factor ds L G fuel St cq A B method j gq tree dt gen pending
    C D m action part slot_id root_id vars_tree reply_cont calls
    Ow At Link Count Steps Seen Builder Read Index Fit Ty Apart TKey Factors Other FKey
    OK X Y Ops Table Vars) as [Damage|[Short|(xs & Len & Run & Attempt)]].
  - now left.
  - right. left. split; [|exact Short].
    destruct (builder_variables _ _ _ _ _ _ _ _ Builder Vars)
      as (ys & keys & fields & _ & _ & _ & _ & Size & Limit & _). now rewrite <- Size.
  - right. right. exists xs. split; [exact Len|]. split; [exact (conj Table (conj Below Vars))|].
    split; [exact Run|]. split; [exact Attempt|].
    eapply carry_response; [|exact (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Builder)|
      exact Read|exact Index|exact Fit|exact Run].
    exact (conj Table (conj Below Vars)).
Qed.

(* The empty-map test must fail on an actual successful registration.
   Expose the overlapping source write and the post-registration
   heaps together, so its presence does not preclude the next call. *)
Definition recorded_registration i origin a pending slot gen :=
  exit_early i origin \/
  exists D m vt, rows vt <> [] /\ registration_pair i origin a pending D m slot gen vt /\
  exists plan history target s,
    let pi := table_reply i plan in
    through_call i origin pi history target /\
    NativeUnrOpaque.store_of (snd target) = Some s /\
    variable_link a (memory s) D m slot gen vt /\
    NativeUnrTableStable.damaging i pi origin history target T_variables [] (vars a) /\
    (fetch (memory s) (divisions_field a) = Some (map_value T_divisions []) \/
     NativeUnrTableStable.damaging i pi origin history target T_divisions [] (divisions_field a)).

Lemma recorded_before : forall i origin a pending C D m action part slot gen t resume stack
    addr idx w s u ix old H,
  owed i -> NativeUnrBufferJoin.led i H origin ->
  NativeUnrOpaque.store_of (snd origin) = Some old -> a < count origin ->
  map_at T_variables [] 0 old (vars a) -> map_at T_divisions [] 0 old (divisions_field a) ->
  registration_end i origin a pending C D m action part slot gen t resume stack addr idx w s u ix ->
  recorded_registration i origin a pending slot gen.
Proof.
  intros * Ow Lead Before Bound Vars Divisions [Early|Finished]; [now left|].
  destruct Finished as (M & n & g & ms & final & vt & reply & stamp & pi & trace & tau &
    own & entry & k & K & N & f & r & _ & _ & _ & _ & _ & _ & _ & End).
  destruct r as [v|e]; [|now left].
  destruct End as [Nonempty [Early|Pair]]; [now left|].
  right. exists (memory (blocks final)),(next (blocks final)),vt.
  split; [exact Nonempty|]. split; [exact Pair|].
  destruct Pair as (plan & history & rho & owned & returned & nextk & stack' & P & b & previous &
    cq & A & B & method & j & gq & tree & dt & gen' & Through & At & Link & Count & Active).
  set (target := (rho, ends nextk stack' (State P b) previous)).
  assert (After : NativeUnrOpaque.store_of (snd target) = Some (State P b))
    by (destruct previous; reflexivity).
  exists plan,history,target,(State P b). split; [exact Through|]. split; [exact After|].
  split; [exact Active|].
  pose proof (proj2 (proj2 Active)) as Now.
  assert (Live : ~ In (EndCell a) history).
  { intros Gone.
    pose proof (NativeUnrTableStable.retired_along _ _ _ _ _ (proj1 Through) _ a Ow Lead (or_introl Gone))
      as Ended.
    assert (Retired : ~ In a (map fst P)) by (destruct previous; exact (proj2 Ended)).
    apply Retired. unfold fetch in Now. change (root (vars a)) with a in Now.
    destruct (lookup a P) eqn:Here; [|discriminate].
    exact (in_map fst _ _ (NativeUnrBufferAgreement.lookup_in _ _ _ Here)). }
  split.
  - refine (NativeUnrTableStable.damage_course _ _ _ _ _ (proj1 Through) _ _ _ _ _ _
      Before After Vars eq_refl Bound Live _).
    cbn [memory]. rewrite Now. intros Eq. injection Eq as E. contradiction.
  - destruct (NativeUnrTableStable.current_map T_divisions [] (State P b) (divisions_field a) eq_refl)
      as [[g0 Empty]|Changed].
    + left. exact (map_fetch _ _ _ _ _ Empty).
    + right. exact (NativeUnrTableStable.damage_course _ _ _ _ _ (proj1 Through) _ _ _ _ _ _
        Before After Divisions eq_refl Bound Live Changed).
Qed.

(* Start from the constructor itself. The first call uses the two
   headers installed there. No post-copy client, tree or exit case
   needs to be chosen in advance. *)
Theorem first_pair : forall i rho owned old resume finish stack P b pc pl ps goal facts
    mode current q first count fc fl,
  let run := declaring_builder pc pl ps goal facts mode current resume finish in
  let start := (rho,Running run stack (State P b)) in
  let initial := at_host i rho owned old run stack in
  owed i -> client_at i initial start ->
  fetch P pc = Some (VObj C_Context fc) ->
  fetch P ps = Some (VSpan q first count) ->
  fetch P pl = Some (VObj C_CoreLimits fl) ->
  let v := empty_builder pc pl q first count in
  let a := S (S (S (S b))) in
  let after := born v (State P a) in
  let call := builder_live pc pl ps goal facts resume finish (at_cell a) in
  let frames := Automatic a :: stack in
  let begin := (rho,Running call frames after) in
  let area := first_site a in
  let nodes := blocks (placed (table_object Leaf)
    (placed (table_object Leaf) (header_storage (S a)))) in
  exists es entry,
    let final := at_host i rho owned entry call frames in
    host_walk initial es final /\
    (forall pi, through_call i start pi es begin) /\ client_at i final begin /\
    forall base pre sigma own h M n K addr idx frame t ty factors
        kind cur conversion result yes no rest cont ret ix w s op x y factor ds L G fuel St
        C action part reply_cont calls,
    let index := at_cell idx in let key := at_cell addr in
    let tail := SSeq (division_selection conversion result yes no) rest in
    let follow := variable_tail kind cur tail cont in
    let k := fun _ : rv => after_register a index key frame t ty factors kind cur follow ret in
    let c := register_code a index key frame t ty factors k in
    let reached := (sigma,Running c K (State M n)) in
    let at_site := at_host i sigma own h c K in
    let u := Syntax.Prim op w s [x;y] in
    source i (table_reply i base) begin pre reached -> client_at i at_site reached ->
    NativeKernelLinear.builder_at M a ds L G fuel St ->
    fetch M key = Some (enc_typed w s u) -> fetch M index = Some (V_index ix) -> fits_index ix ->
    fetch M ty = Some (type_value w s) -> root ty <> a -> root ty <> addr ->
    fetch M factors = Some (VVec (RClass C_Term) [factor]) -> root factors <> a -> root factors <> addr ->
    Syntax.int_ty_ok w s = true -> NativeKernelTrees.term_fits x -> NativeKernelTrees.term_fits y ->
    (op = Syntax.OQuot \/ op = Syntax.ORem) ->
    ((exists width sign term index, Linear.find_var (Linear.svarmap St) width sign term = Some index) /\
     NativeUnrTableStable.damaging i (table_reply i base) begin pre reached T_variables [] (vars a)) \/
    ((exists width sign term, Linear.mem_div (Linear.sdivs St) width sign term = true) /\
     NativeUnrTableStable.damaging i (table_reply i base) begin pre reached T_divisions [] (divisions_field a)) \/
    exists xs, List.length xs = List.length (Linear.svars St) /\
      variable_link a M (memory nodes) (next nodes) 1 0 Leaf /\
      registration_response i begin pre base sigma own h M n K a idx addr frame t ty factors
        kind cur conversion result yes no rest cont ret ix w s op x y fuel
        (slot area) (local_store area) (node_store area) (call_number area) (claim_number area)
        0 Leaf [] 0 C (memory nodes) (next nodes) action part 1 0 Leaf reply_cont calls xs /\
      variable_attempt i begin pre at_site a C (memory nodes) (next nodes) action part 1 0 Leaf
        reply_cont calls addr idx w s u ix /\
      registration_end i begin a 0 C (memory nodes) (next nodes) action part 1 0 Leaf
        reply_cont calls addr idx w s u ix /\ recorded_registration i begin a 0 1 0.
Proof.
  intros * Ow Client Ctx Span Lim v a after call frames begin area nodes.
  destruct (first_physical i rho owned old resume finish stack P b pc pl ps goal facts
    mode current q first count fc fl Ow Client Ctx Span Lim)
    as (es & entry & Walk & Through & At & First).
  exists es,entry. split; [exact Walk|]. split; [exact Through|]. split; [exact At|].
  intros * Steps Seen Builder Read Index Fit Ty Apart TKey Factors Other FKey OK X Y Ops.
  destruct (First base pre sigma own h M n K addr idx frame t ty factors
    kind cur conversion result yes no rest cont ret ix w s op x y factor ds L G fuel St
    C action part reply_cont calls Steps Seen Builder Read Index Fit Ty Apart TKey Factors Other FKey
    OK X Y Ops) as [Prior|[Prior|(xs & Len & Run & Attempt)]].
  - now left.
  - now right; left.
  - assert (Empty : map_at T_variables [] 0 after (vars a)).
    { exists v. split.
      - cbn [after born memory next vars root at_cell lookup]. rewrite Nat.eqb_refl. reflexivity.
      - split; [left|]; reflexivity. }
    destruct At as (_ & (H & Lead & _) & _).
    destruct (initial_variables i (table_reply i base) begin pre sigma c K M n a ds L G fuel St
      after 0 Ow Steps (ex_intro _ H Lead) eq_refl Empty (Nat.lt_succ_diag_r a) Builder)
      as [Vars|Changed]; [right; right|now left].
    exists xs. split; [exact Len|].
    destruct (divisions_header (header_storage (S a)) (NativeCxxLogic.below_nil 0)) as [_ Low].
    destruct (divisions_header _ Low) as [Table Below].
    split; [exact (conj Table (conj Below Vars))|]. split; [exact Run|]. split; [exact Attempt|].
    assert (End : registration_end i begin a 0 C (memory nodes) (next nodes) action part
      1 0 Leaf reply_cont calls addr idx w s u ix).
    { eapply carry_response; [|exact (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Builder)|
        exact Read|exact Index|exact Fit|exact Run].
      exact (conj Table (conj Below Vars)). }
    split; [exact End|].
    assert (Header : map_at T_divisions [] 0 after (divisions_field a)).
    { exists v. split.
      - cbn [after born memory next divisions_field root at_cell lookup]. rewrite Nat.eqb_refl. reflexivity.
      - split; [left|]; reflexivity. }
    eapply recorded_before; [exact Ow|exact Lead|reflexivity|exact (Nat.lt_succ_diag_r a)|
      exact Empty|exact Header|exact End].
Qed.
