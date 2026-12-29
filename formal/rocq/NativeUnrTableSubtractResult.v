From Stdlib Require Import List String Bool ZArith Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxSemantics
  NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelInterface NativeKernelLinearState NativeKernelOrderedTable
  NativeUnrTarget NativeUnrMachine NativeUnrLibrary NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform
  NativeUnrKernelMembers NativeUnrPlatforms NativeUnrBufferMachine NativeUnrTableStored
  NativeUnrTableMachine NativeUnrTableTree NativeUnrTableLogic NativeUnrTableSearch NativeUnrTableAgreement
  NativeUnrTableCompared NativeUnrTablePickedPolicy NativeUnrTablePickedWalk NativeUnrTableCallbacks
  NativeUnrTablePickedDivisions NativeUnrTablePickedHost NativeUnrTableProjection NativeUnrTablePicks
  NativeUnrSpecialSource NativeUnrSpecialCode NativeUnrTableQuestions NativeUnrTableMembers
  NativeUnrTableSites NativeUnrTableCode NativeUnrTableTurns.
From CppL Require Syntax NativeCxxLogic NativeCxxHeapLogic NativeKernelLinear NativeKernelTrees NativeKernelValues NativeKernelLinearMembers
  NativeUnrBufferEndpoint NativeUnrBufferHost NativeUnrBufferEvidence NativeKernelLinearRanges
  NativeUnrBufferJoin NativeUnrBufferSteps NativeUnrBufferSource NativeUnrBufferClient
  NativeCxxOperands NativeUnrMarks NativeUnrRun NativeUnrRunWithin NativeUnrSource
  NativeUnrTableInsert NativeUnrTableStack NativeUnrTableStable NativeKernelLinearValues NativeUnrOpaque
  NativeUnrTableRank NativeUnrTableValues NativeCxxInteger NativeCxxMaps NativeUnrTableBound NativeCxxOrderBridge NativeUnrCalls NativeUnrBufferTags.
From CppL Require Import NativeUnrTableDispatch NativeUnrTableSource
  NativeUnrTableBirth NativeUnrTableArguments NativeUnrTablePathStep NativeUnrTableRegistrationHost NativeUnrTableSubtractCalls
  NativeUnrTableSubtractBridge NativeUnrTableSubtractReference NativeUnrTableSubtractDispatch NativeUnrTableClientPath NativeUnrTableRegistrationConstrain.
From CppL Require Import NativeUnrTableSubtractLoop NativeUnrTableRangeSteps.
From CppL Require NativeUnrTablePathRepeat NativeKernelSubtractDiagnostic.
Import BodySteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation source i pi := (course drawing reply event count (stepping i) pi).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.

Local Abbreviation kernel_marks := NativeUnrRun.kernel_marks.
Local Abbreviation turning := NativeCxxOrderBridge.turning.
Local Abbreviation entry := NativeUnrRun.kernel_enter.
Local Abbreviation opening := NativeUnrRun.kernel_open.
Local Abbreviation term_need := ([Row (i_key T_terms) (i_value T_terms)]).

Local Abbreviation at_exit M f r := (Stopped (NativeUnrTableStack.returned (State M f) r)).


Local Abbreviation converted x y := (NativeCxxInteger.convert (KI 128) (x-y)).
Local Abbreviation fits x y := (NativeCxxInteger.in_kind (KI 128) (x-y)).
Local Abbreviation host_walk := (walk NativeUnrBufferEndpoint.point event NativeUnrBufferEndpoint.stepP).
Local Abbreviation charged := NativeUnrTableStack.charged.

(* Every successful store in a turn changes only the terms member of
   the local expression. The complete caller memory is the same tail
   of this list, even when both arguments name the very same object. *)
Definition working (a : nat) M g rs k :=
  (a,Cell g (enc_expression rs k)) :: M.

Lemma working_map : forall a M g rs k n,
  map_at T_terms (enc_terms rs) g (State (working a M g rs k) n) (result_terms a).
Proof.
  intros. exists (enc_expression rs k).
  split; [cbn [working lookup result_terms at_cell member root memory]; now rewrite Nat.eqb_refl|].
  split; [left|]; reflexivity.
Qed.

Lemma saved_working : forall a M g rs k own h saved N g' t' rs' f,
  term_saved own h saved (working a M g rs k) N (result_terms a) g g' t' ->
  map_at T_terms (rows t') g' (State N f) (result_terms a) ->
  rows t' = enc_terms rs' -> N = working a M g' rs' k.
Proof.
  intros * Store Map Rows. unfold term_saved,row_saved in Store. destruct (Nat.eqb_spec g' g) as [->|Other].
  - destruct Store as [_ ->].
    pose proof (map_fetch _ _ _ _ _ Map) as R.
    rewrite (map_fetch _ _ _ _ _ (working_map a M g rs k f)),Rows in R.
    unfold map_value in R. injection R as Eq. unfold working,enc_expression. now rewrite Eq.
  - destruct Store as [_ Write]. rewrite Rows in Write.
    assert (Put : assign true (working a M g rs k) (result_terms a) (map_value T_terms (enc_terms rs')) =
                   Some (working a M (S g) rs' k)).
    { apply NativeCxxLogic.assign_here. reflexivity. }
    rewrite Put in Write. injection Write as <-.
    destruct Map as (w & CellAt & _).
    cbn [working result_terms at_cell member root memory lookup] in CellAt.
    rewrite Nat.eqb_refl in CellAt. now injection CellAt as <- _.
Qed.

Lemma written_working : forall a M g rs k N j ix x z,
  nth_error (enc_terms rs) j = Some (V_index ix,V_wide x) ->
  assign false (working a M g rs k) (referenced_term (result_terms a) g j) (V_wide z) = Some N ->
  N = working a M g (NativeCxxMaps.replace_at j (ix,z) rs) k.
Proof.
  intros * Row Write. assert (Lt : j < List.length (enc_terms rs)) by
    (apply nth_error_Some; rewrite Row; discriminate).
  assert (Put : assign false (working a M g rs k) (referenced_term (result_terms a) g j) (V_wide z) =
    Some (working a M g (NativeCxxMaps.replace_at j (ix,z) rs) k)).
  { unfold working,enc_expression. rewrite <- NativeKernelLinear.replace_terms.
    apply NativeCxxLogic.assign_here_at.
    cbn [referenced_term result_terms row_at stamped NativeCxxValue.member at_cell NativeCxxValue.path app
      path_set step_get field_get Pos.eqb]. rewrite Row.
    unfold VPair. cbn [option_map path_set step_set field_set field_get Pos.eqb].
    rewrite Pos.eqb_refl. replace (s_second =? s_first)%positive with false by reflexivity.
    cbn [option_map]. rewrite (NativeCxxMaps.list_set_replace _ _ _ _ Lt). reflexivity. }
  rewrite Put in Write. now injection Write.
Qed.

Lemma terms_inj : forall rs rs', enc_terms rs = enc_terms rs' -> rs = rs'.
Proof.
  induction rs as [|[v x] rest IH]; intros [|[w y] other] Eq; try discriminate; [reflexivity|].
  cbn [enc_terms map] in Eq. injection Eq as E -> Others. apply Nat2Z.inj in E.
  rewrite E, (IH _ Others). reflexivity.
Qed.

Lemma terms_after : forall E c p g t keys v f t' keys' g' physical entry_value reqs rs rs',
  term_change E c p g t keys v false f t' keys' g' physical (Normal entry_value) reqs ->
  rows t = enc_terms rs -> rows t' = enc_terms rs' ->
  rows_fit rs -> fits_index v -> rows_fit rs'.
Proof.
  intros * Change Rows Last Fit V.
  inversion Change as [j b Rank At |j b t1 Rank Serve Put Cells At| | |]; subst.
  - rewrite Rows in Last. now rewrite <- (terms_inj _ _ Last).
  - rewrite Put, Rows, NativeKernelLinear.insert_terms in Last.
    rewrite <- (terms_inj _ _ Last). apply NativeKernelLinear.every_insert;
      [exact Fit|split; [exact V|unfold fits_wide; cbn; lia]].
Qed.

Lemma converted_wide : forall x y, fits_wide (converted x y).
Proof.
  intros. rewrite NativeCxxLogic.convert_centers by lia. unfold fits_wide.
  pose proof (Z.mod_pos_bound (x-y+2^(128-1)) (2^128) ltac:(vm_compute; reflexivity)).
  change (128-1)%Z with 127%Z in *. lia.
Qed.

Definition subtract_kind := ByValue (RExp (RClass C_Expression) (RClass C_CoreError)).
Definition diagnostic_value msg :=
  RVal (VExp (RClass C_Expression) (RClass C_CoreError)
    false (NativeKernelSubtractDiagnostic.malformed msg)).

Definition step_result (r : ending control) :=
  match r with
  | Normal CNext => True
  | Normal (CReturn v) => v = diagnostic_value overflow_text
  | Thrown _ => True
  | _ => False
  end.

Definition step_finish ret K s (r : ending control) :=
  match r with Normal c => Running (ret c) K s | Thrown e => Unwound e K s end.
Definition step_client i sigma own h ret K (r : ending control) : NativeUnrBufferEndpoint.point :=
  match r with
  | Normal c => at_host i sigma own h (ret c) K
  | Thrown e => (actual i,(sigma,NativeUnrBufferHost.PUnwound e K own h))
  end.

Definition result_for (post : list (nat * Z) -> ending control -> Prop) i u sigma own K a M k cq gq ret origin initial :=
  exists es events h f full t keys g rs r,
    let target := (sigma,step_finish ret K (State (working a M g rs k) f) r) in
    natural_table T_terms full cq gq t keys /\ rows t = enc_terms rs /\ rows_fit rs /\
    post rs r /\ charged (actual i) r (requests es) /\
    physical_path initial events (step_client i sigma own h ret K r) /\ requests events = requests es /\
    through_call i origin (table_reply i u) es target /\ client_at i (step_client i sigma own h ret K r) target.

Definition result_ready := result_for (fun _ => step_result).

Definition rows_on_next (P : list (nat * Z) -> Prop) rs r :=
  step_result r /\ (r = Normal CNext -> P rs).

Lemma result_weaken : forall (P Q : list (nat * Z) -> ending control -> Prop)
    i u sigma own K a M k cq gq ret origin initial,
  (forall rs r, P rs r -> Q rs r) ->
  result_for P i u sigma own K a M k cq gq ret origin initial ->
  result_for Q i u sigma own K a M k cq gq ret origin initial.
Proof.
  intros * Step (es & events & h & f & full & t & keys & g & rs & r & Table & Rows & Fit & Post & After).
  exists es,events,h,f,full,t,keys,g,rs,r.
  exact (conj Table (conj Rows (conj Fit (conj (Step _ _ Post) After)))).
Qed.

Lemma result_plain : forall P i u sigma own K a M k cq gq ret origin initial,
  result_for (rows_on_next P) i u sigma own K a M k cq gq ret origin initial ->
  result_ready i u sigma own K a M k cq gq ret origin initial.
Proof. intros *. apply result_weaken. intros * OK. exact (proj1 OK). Qed.

Lemma paid_tail : forall (X : Type) (E : platform) (r : ending X) es fs,
  charged E r (requests fs) -> charged E r (requests (es ++ fs)).
Proof.
  intros * Cost e Out Bad. destruct (Cost e Out Bad) as (c & j & ask & Told & Rejected).
  exists c,j,ask. split; [unfold requests; rewrite flat_map_app; apply in_or_app; now right|exact Rejected].
Qed.

Local Abbreviation fail_ret ret := (fun r => NativeUnrSource.finish kernel_layout subtract_kind r ret).
Local Abbreviation diagnostic := NativeUnrTablePathRepeat.diagnostic.
Local Abbreviation diagnostic_cost := NativeUnrTablePathRepeat.diagnostic_cost.
Local Abbreviation diagnostic_result := NativeUnrTablePathRepeat.diagnostic_result.
Local Abbreviation diagnostic_clock := NativeUnrTablePathRepeat.diagnostic_clock.

Lemma failed_turn : forall i u sigma own h K a M k cq gq ret origin pre initial prefix f full t keys g rs,
  let cmd := diagnostic overflow_text (fail_ret ret) in
  let L := working a M g rs k in
  let now := (sigma,Running cmd K (State L f)) in
  natural_table T_terms full cq gq t keys -> rows t = enc_terms rs -> rows_fit rs ->
  physical_path initial prefix (at_host i sigma own h cmd K) -> requests prefix = requests pre ->
  through_call i origin (table_reply i u) pre now -> client_at i (at_host i sigma own h cmd K) now ->
  result_ready i u sigma own K a M k cq gq ret origin initial.
Proof.
  intros * Table Rows Fit Walk Paid Through At.
  destruct (client_progress i origin pre u sigma own h cmd K L f (fail_ret ret) K
    (State L (diagnostic_clock (actual i) f overflow_text))
    (diagnostic_result (actual i) f overflow_text)
    (diagnostic_cost f overflow_text) Through At
    (NativeUnrTablePathRepeat.report_passage _ _ _ _ _ _))
    as (es & events & final & Cost & Bill & Last & Trace & Back).
  exists (pre ++ es),(prefix ++ events),final,(diagnostic_clock (actual i) f overflow_text),full,t,keys,g,rs.
  unfold diagnostic_result in Last,Trace,Back. destruct (serve (actual i) f 0 [Text (String.length overflow_text)]) as [err|] eqn:Serve.
  - exists (Thrown err). split; [exact Table|]. split; [exact Rows|]. split; [exact Fit|].
    split; [exact I|]. split.
    2: { split; [eapply physical_join; [exact Walk|apply physical_client; exact Last]|].
      split; [unfold requests in *; rewrite !flat_map_app; now rewrite Paid,Bill,Cost|exact (conj Trace Back)]. }
    apply paid_tail. rewrite Cost. intros e Eq _. injection Eq as <-.
    do 3 eexists. split; [left; reflexivity|exact Serve].
  - exists (Normal (CReturn (diagnostic_value overflow_text))).
    split; [exact Table|]. split; [exact Rows|]. split; [exact Fit|]. split; [reflexivity|].
    split; [intros e Eq; discriminate|].
    split; [eapply physical_join; [exact Walk|apply physical_client; exact Last]|].
    split; [unfold requests in *; rewrite !flat_map_app; now rewrite Paid,Bill,Cost|exact (conj Trace Back)].
Qed.

Lemma charges_app : forall a b c d,
  requests a = requests b -> requests c = requests d -> requests (a ++ c) = requests (b ++ d).
Proof. unfold requests. intros * A B. rewrite !flat_map_app,A,B. reflexivity. Qed.

(* At the turn boundary the same physical table is again available.
   The logical result still occupies the original local cell. *)
Theorem result_turn : forall i u sigma own h K M c full cq gq t keys g rs
    a env donor ret v y k,
  let N := working a M g rs k in
  let body := term_iteration a env donor subtract_kind None ret in
  let origin := (sigma,Running body K (State N c)) in
  let initial := at_host i sigma own h body K in
  natural_table T_terms full cq gq t keys -> rows t = enc_terms rs -> rows_fit rs ->
  root donor <> a -> fetch N donor = Some (VPair (V_index v) (V_wide y)) ->
  fits_index v -> fits_wide y -> client_at i initial origin ->
  result_ready i u sigma own K a M k cq gq ret origin initial.
Proof.
  intros i u sigma own h K M c [C D [B m] op part] cq gq t keys g rs a env donor ret v y k
    N body origin initial Table Rows Fit Other Pair V Y At.
  pose proof (natural_blocks _ _ (HStore (State [] c) (State N c) (State B m) op part) _ _ _ _
    eq_refl Table) as Ready.
  assert (Map : map_at T_terms (rows t) g (State N c) (result_terms a))
    by (rewrite Rows; apply working_map).
  destruct (subtract_turn i u (State N c) sigma own h K N c B m op part cq gq t keys g rs a env donor
    subtract_kind None ret v y Ready Map Rows Other Pair V Y At) as
    (front & first & prefix & mem & physical & es & fs & saved & U & f & r & t' & keys' & g' &
     Open & FFree & Free & Seg & Safe & Same & Cost & Through & Back & Tbl & Last & Store & Change & Next).
  pose proof (physical_join _ _ _ _ _ (physical_client _ _ _ Open) (physical_member _ _ _ _ _ Seg)) as Walk.
  pose proof (charges_app _ _ _ _ (eq_trans FFree (eq_sym Free)) (eq_sym Same)) as Paid.
  destruct r as [entry_value|e].
  2: { destruct Next as [Denied ->].
    exists (prefix ++ es),(first ++ fs),(at_clock saved f),f,
      (HStore C D (State B m) op part),t,keys,g,rs,(Thrown e).
    split; [exact Table|]. split; [exact Rows|]. split; [exact Fit|]. split; [exact I|].
    split; [apply paid_tail; rewrite Same; intros err Eq; injection Eq as <-; apply (Cost e eq_refl)|]. split; [exact Walk|].
    split; [exact Paid|exact (conj Through Back)]. }
  destruct Next as (j & b & x & rs' & adjusted & L & failure & more & events & after &
    Entry & Eq & Row & No & No' & Steps & _ & Trace & Linked & Put & Updated & EndMap &
    Report & Write & Enc & Written & Here & Rank & Kept & Live & ReadBack & Erase).
  pose proof (terms_after _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Change Rows Enc Fit V) as Fit'.
  pose proof (saved_working _ _ _ _ _ _ _ _ _ _ _ _ _ Store Last Enc) as FirstShape.
  rewrite FirstShape in Write. rewrite Enc in Row.
  set (z := converted x y). set (terms := NativeCxxMaps.replace_at j (v,z) rs').
  assert (FitZ : rows_fit terms).
  { apply NativeKernelLinear.every_replace; [exact Fit'|split; [exact V|apply converted_wide]]. }
  pose proof (written_working _ _ _ _ _ _ _ _ _ _ Row Write) as FinalShape.
  rewrite FinalShape in Trace, Linked, Erase.
  pose proof (physical_join _ _ _ _ _ Walk (physical_client _ _ _ Steps)) as All.
  pose proof (charges_app _ _ _ _ Paid (eq_trans No' (eq_sym No))) as Pay.
  set (changed := remapped b (V_wide z) t').
  destruct (fits x y) eqn:Ok.
  2: { rewrite (Report _ eq_refl) in All, Trace, Linked.
    exact (failed_turn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      Updated Written FitZ All Pay Trace Linked). }
  destruct (Z.eqb (converted x y) 0) eqn:Zero.
  2: { cbn [next_term] in All,Trace,Linked. rewrite Zero in All,Trace,Linked.
    exists ((prefix ++ es) ++ more),((first ++ fs) ++ events),after,(S (S (S f))),adjusted,
      changed,keys',g',terms,(Normal CNext).
    split; [exact Updated|]. split; [exact Written|]. split; [exact FitZ|]. split; [exact I|].
    split; [intros err Bad; discriminate|]. split; [exact All|].
    split; [exact Pay|exact (conj Trace Linked)]. }
  destruct (Erase eq_refl eq_refl)
    as (final & ee & ff & erased & after_mem & out & names &
        Del & Good & FreeE & FreeF & Done & Seen & Post & Placed & Wrote & Removed & Short & _).
  rewrite Written, NativeKernelLinear.remove_terms in Short.
  pose proof (saved_working _ _ _ _ _ _ _ _ _ _ _ _ _ Wrote Placed Short) as After.
  rewrite After in Done,Seen.
  cbn [next_term] in All. rewrite Zero in All.
  exists (((prefix ++ es) ++ more) ++ ee),(((first ++ fs) ++ events) ++ ff),
    (at_clock erased (S (S (S f)))),(S (S (S f))),final,out,names,(S g'),(remove_at j terms),(Normal CNext).
  split; [exact Post|]. split; [exact Short|]. split; [now apply NativeKernelLinear.every_remove|].
  split; [exact I|]. split; [intros err Bad; discriminate|].
  split; [exact (physical_join _ _ _ _ _ All (physical_member _ _ _ _ _ Del))|].
  split; [exact (charges_app _ _ _ _ Pay (eq_trans FreeF (eq_sym FreeE)))|exact (conj Done Seen)].
Qed.
