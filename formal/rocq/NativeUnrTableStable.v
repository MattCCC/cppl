(* Between calls of Builder::divisions_.try_emplace, use the actual source
   course to account for retirement, writes and generation changes.
   Dispatch through the physical header with its original node heap. *)
From Stdlib Require Import List String ZArith Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelProgram NativeKernelEncoding NativeKernelLinearState NativeKernelOrderedTable
  NativeKernelSourceDispatch NativeUnrTarget NativeUnrMachine NativeUnrLibrary NativeUnrHost
  NativeUnrAdaptive NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrKernelMembers
  NativeUnrBufferMachine NativeUnrTableMachine NativeUnrTableTree NativeUnrTableStored
  NativeUnrTableLogic NativeUnrTableSearch NativeUnrTableAgreement NativeUnrSpecialSource NativeUnrTableCompared
  NativeUnrTableCallbacks NativeUnrTablePickedHost NativeUnrTableProjection NativeUnrTablePicks
  NativeUnrTableBuilder NativeUnrTableBirth.
From CppL Require NativeCxxLogic NativeCxxHeapLogic NativeCxxOperands NativeKernelLinearMembers
  NativeUnrCalls NativeUnrRun NativeUnrMarks NativeUnrSource NativeUnrTableDispatch
  NativeUnrBufferHost NativeUnrBufferJoin NativeUnrBufferClient
  NativeUnrBufferAgreement NativeUnrBufferEndpoint
  NativeUnrBufferStoreSites NativeUnrOpaque NativeKernelProjectionApart.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation run_entry := NativeUnrRun.kernel_enter.
Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Abbreviation led := NativeUnrBufferJoin.led.
Local Abbreviation enter := (NativeUnrHost.entered captured).
Local Abbreviation open := (NativeUnrHost.opened captured).
Local Abbreviation source i pi := (course drawing reply event count (stepping i) pi).
Local Abbreviation store_of := NativeUnrOpaque.store_of.
Local Abbreviation once := NativeUnrBufferAgreement.once.
Local Abbreviation framed := NativeUnrBufferClosures.framed.
Local Abbreviation automatics := NativeUnrBufferStack.automatics.
Local Abbreviation apart := NativeKernelProjectionApart.divergent.
Local Abbreviation path := NativeCxxValue.path.
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation host_walk := (walk NativeUnrBufferEndpoint.point event NativeUnrBufferEndpoint.stepP).

(* The caller of define need not have distinct cell numbers. Uniqueness
   of active automatics suffices to account for every EndCell. *)
Definition unique_automatics K M :=
  Forall (fun a => once a M) (automatics K).

Definition unique_stack x :=
  match x with
  | Running _ K s | Unwound _ K s => unique_automatics K (memory s)
  | Stopped _ => True
  end.

Definition past a s := a < next s /\ ~ In a (map fst (memory s)).
Definition retired a x :=
  match x with
  | Running _ _ s | Unwound _ _ s => past a s
  | Stopped _ => True
  end.

Lemma unique_push : forall s v K, NativeUnrBufferStack.bounded s ->
  unique_automatics K (memory s) ->
  unique_automatics (Automatic (next s) :: K) (memory (born v s)).
Proof.
  intros s v K Bound Old.
  assert (Fresh : once (next s) (memory (born v s))).
  { unfold once. cbn [born memory map fst filter]. rewrite Nat.eqb_refl.
    assert (Empty : filter (Nat.eqb (next s)) (map fst (memory s)) = []).
    { destruct (filter _ _) as [|a l] eqn:Eq; [reflexivity|].
      assert (Used : In a (filter (Nat.eqb (next s)) (map fst (memory s))))
        by (rewrite Eq; left; reflexivity).
      apply filter_In in Used as [Used Same]. apply Nat.eqb_eq in Same. subst a.
      exact (False_rect _ (Nat.lt_irrefl _ (Bound _ Used))). }
    rewrite Empty. constructor; [intros []|constructor]. }
  constructor; [exact Fresh|]. unfold unique_automatics in Old. rewrite Forall_forall in Old |- *. intros a Held.
  destruct (Nat.eqb_spec a (next s)) as [->|Ne]; [exact Fresh|].
  unfold once. cbn [born memory map fst filter].
  rewrite (proj2 (Nat.eqb_neq _ _) Ne). exact (Old a Held).
Qed.

Lemma unique_pop : forall K s t b,
  NativeUnrBufferStack.bounded s -> unique_automatics (Automatic b :: K) (memory s) ->
  release b s = Some t ->
  unique_automatics K (memory t) /\ forall a, EndCell b = EndCell a \/ past a s -> past a t.
Proof.
  intros K [M n] t b Bound Old Exit. unfold release in Exit. cbn [memory] in Exit.
  destruct M as [|[a cl] M]; [discriminate|].
  destruct (Nat.eqb_spec b a) as [<-|]; [|discriminate]. injection Exit as <-.
  unfold unique_automatics in Old |- *. cbn [automatics] in Old. apply Forall_cons_iff in Old as [Single Rest]. split.
  - rewrite Forall_forall in Rest |- *. exact (fun a I => NativeUnrBufferAgreement.once_tail _ _ _ _ (Rest a I)).
  - intros a [Same|[Low Gone]].
    + injection Same as <-. split; [exact (Bound b (or_introl eq_refl))|].
      exact (NativeUnrBufferAgreement.once_head _ _ _ Single).
    + exact (conj Low (fun I => Gone (or_intror I))).
Qed.

Lemma unique_step : forall E pick x ev y, framed x -> unique_stack x ->
  step E enter open pick x = Some (ev,y) ->
  unique_stack y /\ forall a, ev = EndCell a \/ retired a x -> retired a y.
Proof.
  intros E pick [c K s|ex K s|o] ev y Frames Old Step;
    cbn [step] in Step; [| |discriminate]; cbn [unique_stack] in Old.
  - destruct Frames as (G & (_ & _ & Bound & _) & fresh & Scope & _).
    destruct c; cbn [NativeUnrMachine.perform] in Step;
      repeat match type of Step with context [match ?r with _ => _ end] => destruct r eqn:? end;
      unfold NativeUnrMachine.wrong in Step; injection Step as <- <-; cbn [unique_stack retired];
      try solve [split; [exact I|intros; exact I]];
      try solve [split; [exact Old|intros a [Bad|Gone]; [discriminate|exact Gone]]];
      try solve [split; [exact Old|intros a [Bad|[Lt Gone]];
        [discriminate|exact (conj (Nat.lt_lt_succ_r _ _ Lt) Gone)]]];
      try solve [eapply unique_pop; eassumption].
    + match goal with Put : assign _ _ _ _ = Some _ |- _ =>
        pose proof (NativeUnrBufferActive.assign_names _ _ _ _ _ Put) as Keys end.
      unfold unique_automatics, once, past in *. cbn [memory next]. rewrite Keys.
      split; [exact Old|intros a [Bad|H]; [discriminate|exact H]].
    + split; [exact (unique_push _ _ _ Bound Old)|].
      intros a [Bad|[Lt Gone]]; [discriminate|]. split; [exact (Nat.lt_lt_succ_r _ _ Lt)|].
      intros [Same|InM]; [exact (Nat.lt_neq _ _ Lt (eq_sym Same))|exact (Gone InM)].
    + destruct f; try solve [split; [exact Old|intros x [Bad|H]; [discriminate|exact H]]].
      destruct Scope as [No _]. contradiction.
  - destruct Frames as (G & _ & _ & Bound & _). unfold NativeUnrMachine.unwind in Step.
    repeat match type of Step with context [match ?r with _ => _ end] => destruct r eqn:? end;
      unfold NativeUnrMachine.wrong in Step; injection Step as <- <-; cbn [unique_stack retired];
      try solve [split; [exact I|intros; exact I]];
      try solve [split; [exact Old|intros a [Bad|Gone]; [discriminate|exact Gone]]].
    eapply unique_pop; eassumption.
Qed.

Lemma unique_led : forall i G d, owed i -> led i G d -> unique_stack (snd d).
Proof.
  intros i G d Ow Run. induction Run as [sigma|G d a ev y Run IH Step]; [constructor|].
  unfold stepping, pace in Step.
  destruct (NativeUnrMachine.step _ _ _ _ _) as [[e x]|] eqn:One; [|discriminate].
  injection Step as <- <-.
  exact (proj1 (unique_step _ _ _ _ _ (NativeUnrBufferClosures.frames_along _ _ _ Ow Run) IH One)).
Qed.

Theorem retired_along : forall i pi d es z, source i pi d es z ->
  forall G a, owed i -> led i G d -> In (EndCell a) es \/ retired a (snd d) -> retired a (snd z).
Proof.
  intros i pi d es z Run. induction Run as [d|d ev y es z One Rest IH];
    intros G a Ow Lead Gone; [destruct Gone as [[]|Gone]; exact Gone|].
  apply (IH _ _ Ow (NativeUnrBufferJoin.LedNext i _ _ _ _ _ Lead One)).
  unfold on, stepping, pace in One.
  destruct (step _ _ _ _ _) as [[e x]|] eqn:Step; [|discriminate].
  injection One as <- <-. destruct Gone as [[End|Tail]|Gone]; [right|now left|right].
  all: apply (proj2 (unique_step _ _ _ _ _ (NativeUnrBufferClosures.frames_along _ _ _ Ow Lead)
      (unique_led _ _ _ Ow Lead) Step)); first [now left | now right].
Qed.

(* The actual dispatch for try_emplace reads the receiver before the
   first comparison, declaration or request. *)
Lemma receiver_load : forall p key,
  exists k, run_entry 136 (division_args p key) = Load p k.
Proof.
  intros p [[w s] v]. set (kv := Keys.enc_key (w,s,v)).
  pose proof (NativeUnrTableDispatch.insert_entry "try_emplace" 136 (RVal kv) (RVal (VBool true))
              (or_intror (conj eq_refl eq_refl))) as Entry.
  rewrite (NativeUnrRun.kernel_tabled _ _ _ (NativeUnrMarks.table_entry_found _ _ _ _ Entry)).
  unfold division_args. fold kv. unfold NativeUnrSource.table_program. rewrite Entry, Pos.eqb_refl.
  eexists. reflexivity.
Qed.

(* No claim about the caller's prior definitions is needed to derive
   the two-step fault in the bad case. *)
Theorem receiver_alive : forall i pi d es sigma p key k K s G,
  let dst := (sigma,Running (Invoke 136 (division_args p key) k) K s) in
  owed i -> led i G d -> source i pi d es dst ->
  ~ In (EndCell (root p)) es \/
  forall policy, source i policy dst [Action Control; Fault Access] (sigma,Stopped Undefined).
Proof.
  intros i pi d es sigma p key k K s G dst Ow Lead Run.
  destruct (lookup (root p) (memory s)) as [cl|] eqn:Look.
  { left. intro E. destruct (retired_along _ _ _ _ _ Run _ _ Ow Lead (or_introl E)) as [_ Gone].
    apply Gone. exact (in_map fst _ _ (NativeUnrBufferAgreement.lookup_in _ _ _ Look)). }
  right. intro policy. unfold dst.
  assert (Missing : fetch (memory s) p = None) by (unfold fetch; now rewrite Look).
  destruct (receiver_load p key) as (read & Entry).
  assert (Start : enter 136 (division_args p key) = Load p read)
    by (rewrite NativeUnrCalls.same_entered; exact Entry).
  econstructor 2 with (x' := (sigma,Running (Load p read) (Caller k :: K) s)).
  - unfold on, stepping, pace. cbn [snd fst step NativeUnrMachine.perform]. now rewrite Start.
  - econstructor; [|constructor]. unfold on, stepping, pace.
    cbn [snd fst step NativeUnrMachine.perform]. now rewrite Missing.
Qed.

Theorem no_intervening_release : forall i pi d es sigma p key k K s G,
  let dst := (sigma,Running (Invoke 136 (division_args p key) k) K s) in
  owed i -> ready i -> led i G d -> source i pi d es dst -> ~ In (EndCell (root p)) es.
Proof.
  intros i pi d es sigma p key k K s G dst Ow Ready Lead Run.
  destruct (receiver_alive _ _ _ _ _ _ _ _ _ _ _ Ow Lead Run) as [Safe|Bad]; [exact Safe|].
  destruct (NativeUnrBufferEvidence.course_led _ _ _ _ _ Run _ Lead) as [H Visit].
  destruct (NativeUnrBufferEvidence.course_led _ _ _ _ _ (Bad pi) _ Visit) as [J End].
  destruct (NativeUnrBufferDefinitions.led_reaches _ _ _ Ready End) as (start & policy & Done).
  exact (False_rect _ (proj2 (call_paces i start Ready policy) _ Done (or_introl eq_refl))).
Qed.

(* Test equality of the image, so a write of the existing contents or
   a change of generation alone does not count as a discrepancy. *)
Lemma current_map : forall T rs s p, version p = None ->
  (exists g, map_at T rs g s p) \/ fetch (memory s) p <> Some (map_value T rs).
Proof.
  intros T rs s p Plain. unfold fetch.
  destruct (lookup _ _) as [[g v]|] eqn:Here; [|right; discriminate].
  unfold current. rewrite Plain. cbn [contents].
  destruct (path_get _ _) as [w|] eqn:Read; [|right; discriminate].
  destruct (NativeCxxOperands.value_same w (map_value T rs)) eqn:Same.
  - apply NativeCxxOperands.value_same_iff in Same. subst w. left. exists g,v.
    exact (conj Here (conj (or_introl Plain) Read)).
  - right. intros Eq. injection Eq as E. apply NativeCxxOperands.value_same_iff in E. congruence.
Qed.

Lemma change_command : forall E pick x b q w y s t,
  step E enter open pick x = Some (ChangeCell b q w,y) ->
  store_of x = Some s -> store_of y = Some t ->
  exists k K, x = Running (Write b q w k) K s /\ y = Running k K t /\ next t = next s.
Proof.
  intros E pick [c K u|ex K u|o] b q w y s t Step Before After;
    cbn [step] in Step;
    [destruct c; cbn [NativeUnrMachine.perform] in Step|unfold NativeUnrMachine.unwind in Step|discriminate].
  all: repeat match type of Step with context [match ?r with _ => _ end] => destruct r eqn:? end;
    unfold NativeUnrMachine.wrong in Step; try discriminate Step.
  injection Step as <- <- <- <-. injection Before as <-. injection After as <-.
  do 2 eexists. exact (conj eq_refl (conj eq_refl eq_refl)).
Qed.

Definition damaging i pi d es z T rs p :=
  exists prefix suffix sigma K s b q w k N g,
    es = prefix ++ ChangeCell b q w :: suffix /\
    source i pi d prefix (sigma,Running (Write b q w k) K s) /\
    source i pi (sigma,Running k K (State N (next s))) suffix z /\
    map_at T rs g s p /\ assign b (memory s) q w = Some N /\
    fetch N p <> Some (map_value T rs) /\
    root p = root q /\ apart (path q) (path p) = false.

Lemma damage_course : forall i pi d es z, source i pi d es z ->
  forall T rs g p s t, store_of (snd d) = Some s -> store_of (snd z) = Some t ->
  map_at T rs g s p -> version p = None -> root p < count d ->
  ~ In (EndCell (root p)) es ->
  fetch (memory t) p <> Some (map_value T rs) -> damaging i pi d es z T rs p.
Proof.
  intros i pi d es z Steps. induction Steps as [d|[sigma x] ev y es z One Steps IH];
    intros T rs g p s t Before After Map Plain Low Safe Diff.
  - rewrite Before in After. injection After as <-. exact (False_rect _ (Diff (map_fetch _ _ _ _ _ Map))).
  - pose proof One as Edge. unfold on, stepping, pace in Edge. cbn [snd fst] in Edge.
    destruct (step _ _ _ _ _) as [[e u]|] eqn:Step; [|discriminate].
    injection Edge as <- <-.
    assert (Live : ~ spoiled u).
    { intros [Bad|Bad]; subst u; inversion Steps; subst; discriminate. }
    assert (Ready : exists w, store_of u = Some w).
    { destruct u as [| |[| | |]]; try (eexists; reflexivity); exfalso; apply Live;
        [left|right]; reflexivity. }
    destruct Ready as [w Kept].
    destruct (current_map T rs w p Plain) as [[g' Same]|Lost].
    + assert (Low' : root p < clock_of u).
      { change (root p < clock_of x) in Low.
        destruct (NativeUnrPlatforms.step_clock _ _ _ _ _ _ _ Step) as [Lt|[_ [Bad|Eq]]];
          [lia|contradiction|rewrite Eq; exact Low]. }
      destruct (IH _ _ _ _ _ _ Kept After Same Plain Low' (fun I => Safe (or_intror I)) Diff)
        as (pre & post & tau & K & s' & b & q & v & k & N & j & -> & Prefix & Rest).
      exists (e :: pre),post,tau,K,s',b,q,v,k,N,j. split; [reflexivity|]. split; [|exact Rest].
      econstructor; [exact One|exact Prefix].
    + destruct (affects p e) eqn:Hit.
      2: { destruct (map_step _ _ _ _ _ _ _ _ _ _ _ _ _ Step Before Kept Map Plain Low Hit) as [g' New].
           exact (False_rect _ (Lost (map_fetch _ _ _ _ _ New))). }
      destruct e as [| |a|b q v| | | | |]; try discriminate.
      { apply Nat.eqb_eq in Hit. exfalso. apply Safe. left. now rewrite Hit. }
      apply andb_prop in Hit as [Root Same]. apply Nat.eqb_eq in Root. apply negb_true_iff in Same.
      pose proof (changed_image _ _ _ _ _ _ _ _ _ _ _ Step Before Kept) as Write.
      destruct (change_command _ _ _ _ _ _ _ _ _ Step Before Kept) as (k & K & -> & -> & Clock).
      destruct w as [N n]. cbn [next] in Clock. subst n.
      exists [],es,sigma,K,s,b,q,v,k,N,g. split; [reflexivity|]. split; [constructor|].
      exact (conj Steps (conj Map (conj Write (conj Lost (conj Root Same))))).
Qed.

(* Stable calls can change generation, clock, frames, ownership, picks
   and all other members. The tables differ only if an actual successful
   assignment first destroyed the old map image, or the next call faults. *)
Definition restored area entry gq t dt sigma v k K own M c E :=
  let p := receiver area in
  let a := slot area in
  exists g, linked area entry gq t dt g /\
    map_at T_divisions (rows t) g (State M c) p /\ NativeCxxLogic.below c M /\
    launch_site area (invoked E sigma p v k K own entry) =
      Some (Action Control, waiting_for p a g t v k K own entry,
        in_table [HLoc (Slot (at_cell a)); HVal v; HVal (VBool true)]
          (HStore (State [] (S c)) (local_store area) (node_store area)
            (call_number area) (claim_number area))).

Theorem stable_calls : forall i pi area h gq t dt g sigma own k K M c r es
    tau held entry nextk frames N d key,
  let p := receiver area in
  let src := (sigma,ends k K (State M c) r) in
  let dst := (tau,Running (Invoke 136 (division_args p key) nextk) frames (State N d)) in
  owed i -> client_at i (response_point (actual i) sigma own h k K r 0) src ->
  linked area h gq t dt g -> source i pi src es dst ->
  client_at i (invoked (actual i) tau p (Keys.enc_key key) nextk frames held entry) dst ->
  restored area entry gq t dt tau (Keys.enc_key key) nextk frames held N d (actual i) \/
  (fetch N p <> Some (map_value T_divisions (rows t)) /\
   damaging i pi src es dst T_divisions (rows t) p) \/
  (forall policy, source i policy dst [Action Control; Fault Access] (tau,Stopped Undefined)).
Proof.
  intros i pi area h gq t dt g sigma own k K M c r es tau held entry nextk frames N d key
    p src dst Ow Client Link Run Next.
  pose proof (projected_view _ _ _ _ _ _ _ _ _ Client) as View.
  destruct Client as ([_ Seen] & (G & Lead & _) & _).
  destruct (receiver_alive _ _ _ _ _ _ _ _ _ _ _ Ow Lead Run) as [Safe|Bad]; [|now right; right].
  assert (Tidy : NativeUnrBufferHost.tidy (actual i) own h).
  { destruct r; cbn [src response_point ends snd turn_number done] in Seen;
      inversion Seen; assumption. }
  pose proof (linked_view _ _ _ _ _ _ _ _ _ Link Tidy View) as Map.
  destruct Link as (Table & Nodes & Rows & Fit & _ & Own).
  destruct (current_map T_divisions (rows t) (State N d) p (proj1 Own)) as [[g' New]|Diff].
  - left. destruct (entering _ _ _ _ _ _ _ _ _ _ Next) as (T & Visible & Tags & _).
    pose proof (separate_map _ _ _ _ _ _ _ Tags New Own) as Free.
    exists g'. split.
    + split; [exact Table|]. split; [exact Nodes|]. split; [exact Rows|]. split; [exact Fit|].
      split; [|exact Own]. exact (projected_map _ _ _ _ _ _ _ New Visible Free).
    + split; [exact New|]. split; [exact (caller_below _ _ _ _ _ T Visible)|].
      unfold launch_site. destruct area.
      rewrite (dispatch_exact _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ New Own Visible Free). reflexivity.
  - right. left. split; [exact Diff|].
    assert (Current : store_of (snd src) = Some (State M c)) by (destruct r; reflexivity).
    assert (Low : root p < count src).
    { assert (Bound : root p < c).
      { destruct Map as (v & Read & _). exact (caller_below _ _ _ _ _ Tidy View _ _ Read). }
      destruct r; exact Bound. }
    exact (damage_course _ _ _ _ _ Run _ _ _ _ _ (State N d) Current eq_refl Map (proj1 Own) Low Safe Diff).
Qed.

(* The exchange case writes a subscript or .second. At divisions_
   itself a structural replacement must carry a container. *)
Lemma map_replacement : forall i G sigma K s q w k rs,
  owed i -> led i G (sigma,Running (Write true q w k) K s) ->
  path q = [PField F_divisions_] ->
  fetch (memory s) q = Some (map_value T_divisions rs) ->
  NativeUnrBufferStack.container_value w.
Proof.
  intros * Ow Run Path Read.
  destruct (NativeUnrBufferStoreSites.reviewed_store _ _ _ _ _ _ _
    (NativeUnrBufferClosures.frames_along _ _ _ Ow Run))
    as [[_ Sized]|[[Bad _]|[(old & Get & Op)|[(pre & last & Eq & Which) _]]]].
  - exact Sized.
  - discriminate Bad.
  - rewrite Read in Get. injection Get as <-.
    inversion Op; subst; try discriminate.
    match goal with Eq : adapt _ _ ?v = Some _ |- _ =>
      destruct v; try discriminate Eq; injection Eq as <-; exact I end.
  - rewrite Path in Eq. destruct pre as [|st tail].
    + injection Eq as <-. destruct Which as [[j Eq]|Eq]; discriminate Eq.
    + injection Eq as _ Eq. symmetry in Eq. apply app_eq_nil in Eq as [_ Bad]. discriminate.
Qed.

Lemma different_field : forall a q b s w N g rs,
  map_at T_divisions rs g s (divisions_field a) ->
  root q = a -> path q = [PField F_divisions_] -> assign b (memory s) q w = Some N ->
  fetch N (divisions_field a) <> Some (map_value T_divisions rs) -> w <> map_value T_divisions rs.
Proof.
  intros a q b s w N g rs (v & Look & _) Root Path Put Diff ->. apply Diff.
  change (lookup a (memory s) = Some (Cell g v)) in Look.
  unfold assign in Put. rewrite Root, Look in Put. destruct (current _ _); [|discriminate].
  destruct (path_set _ _ _) as [u|] eqn:SetAt; [|discriminate].
  injection Put as <-. unfold fetch. change (root (divisions_field a)) with a.
  rewrite (NativeCxxHeapLogic.lookup_update_same _ _ _ _ Look).
  rewrite Path in SetAt.
  exact (NativeKernelLinearMembers.path_get_set _ _ _ _ (proj2 (divisions_owner a)) SetAt).
Qed.

Definition builder_write a rs s b q w :=
  root q = a /\
  ((path q = [] /\ exists c fs, fetch (memory s) q = Some (VObj c fs) /\
      field_get F_divisions_ fs = Some (map_value T_divisions rs) /\
      (b = false -> w = moved_from (VObj c fs))) \/
   (path q = [PField F_divisions_] /\ fetch (memory s) q = Some (map_value T_divisions rs) /\
      w <> map_value T_divisions rs /\ (b = true -> NativeUnrBufferStack.container_value w)) \/
   (exists j tail x y old, path q = PField F_divisions_ :: PRow j :: tail /\
      nth_error rs j = Some (x,y) /\ path_get tail (VPair x y) = Some old /\
      fetch (memory s) q = Some old)).

Lemma inspect_write : forall i G sigma K s b q w k N g rs a,
  owed i -> led i G (sigma,Running (Write b q w k) K s) ->
  map_at T_divisions rs g s (divisions_field a) ->
  assign b (memory s) q w = Some N ->
  fetch N (divisions_field a) <> Some (map_value T_divisions rs) ->
  root (divisions_field a) = root q -> apart (path q) (path (divisions_field a)) = false ->
  builder_write a rs s b q w.
Proof.
  intros * Ow Run Map Put Diff Same Hit.
  assert (Root : root q = a) by exact (eq_sym Same). split; [exact Root|].
  destruct (NativeCxxLogic.assign_reads _ _ _ _ _ Put) as [old Read].
  pose proof Map as Placed. destruct Map as (base & Look & _ & Field).
  change (lookup a (memory s) = Some (Cell g base)) in Look.
  change (path_get [PField F_divisions_] base = Some (map_value T_divisions rs)) in Field.
  destruct base; try discriminate Field.
  cbn [path_get step_get] in Field.
  destruct (field_get _ _) as [m|] eqn:Here; [|discriminate]. injection Field as ->.
  pose proof Read as Prior. unfold fetch in Read. rewrite Root, Look in Read.
  destruct (current _ _); [|discriminate]. cbn [contents] in Read.
  change (apart (path q) [PField F_divisions_] = false) in Hit.
  destruct (path q) as [|st tail] eqn:Path.
  - left. split; [reflexivity|]. injection Read as <-. do 2 eexists.
    split; [exact Prior|]. split; [exact Here|]. intro Flag. subst b.
    destruct (NativeUnrBufferStoreSites.whole_store _ _ _ _ _ _ _ _ _ Ow Run Path)
      as [[Bad _]|(v & Get & Op)]; [discriminate|].
    rewrite Prior in Get. injection Get as <-.
    destruct (NativeUnrBufferStoreSites.nonstructural _ _ Op) as [[_ [Bad _]]|[_ Eq]]; [discriminate|exact Eq].
  - right. cbn [apart] in Hit.
    destruct (NativeCxxOperands.step_same _ _) eqn:First; [|discriminate].
    apply NativeCxxOperands.step_same_iff in First. subst st.
    cbn [path_get step_get] in Read. rewrite Here in Read.
    destruct tail as [|st tail].
    + left. injection Read as <-. split; [reflexivity|]. split; [exact Prior|]. split.
      * exact (different_field _ _ _ _ _ _ _ _ Placed Root Path Put Diff).
      * intros ->. exact (map_replacement _ _ _ _ _ _ _ _ _ Ow Run Path Prior).
    + right. destruct st; try discriminate Read.
      cbn [path_get map_value step_get] in Read.
      destruct (nth_error _ _) as [[x y]|] eqn:Row; [|discriminate].
      do 5 eexists. exact (conj eq_refl (conj Row (conj Read Prior))).
Qed.

(* The header has no rows at birth. A genuine discrepancy before
   the first dispatch requires a write to the whole object or directly
   to divisions_. An element or subobject write cannot account for it. *)
Theorem first_dispatch : forall i sigma own h k ret K M c pc pl ps goal facts kind current q first count fc fl,
  let run := declaring_builder pc pl ps goal facts kind current k ret in
  let start := (sigma, Running run K (State M c)) in
  let initial := at_host i sigma own h run K in
  owed i -> client_at i initial start ->
  fetch M pc = Some (VObj C_Context fc) ->
  fetch M ps = Some (VSpan q first count) ->
  fetch M pl = Some (VObj C_CoreLimits fl) ->
  let v := empty_builder pc pl q first count in
  let a := S (S (S (S c))) in
  let p := divisions_field a in
  let call := builder_live pc pl ps goal facts k ret (at_cell a) in
  let after := born v (State M a) in
  let K' := Automatic a :: K in
  let src := (sigma, Running call K' after) in
  forall pi es tau nextk frames held entry N d key,
  let dst := (tau,Running (Invoke 136 (division_args p key) nextk) frames (State N d)) in
  source i pi src es dst ->
  client_at i (invoked (actual i) tau p (Keys.enc_key key) nextk frames held entry) dst ->
  exists pre saved,
    let trace := pre ++ [BeginCell v] in
    let final := at_host i sigma own saved call K' in
    requests pre = [] /\ host_walk initial trace final /\
    client_at i final src /\ linked (first_site a) saved 0 Leaf [] 0 /\
    source i pi start (trace ++ es) dst /\
    (restored (first_site a) entry 0 Leaf [] tau (Keys.enc_key key) nextk frames held N d (actual i) \/
     (forall policy, source i policy dst [Action Control; Fault Access] (tau,Stopped Undefined)) \/
     (fetch N p <> Some (map_value T_divisions []) /\
      exists prefix suffix H rho stack s b loc w resume changed g,
        let write := (rho,Running (Write b loc w resume) stack s) in
        es = prefix ++ ChangeCell b loc w :: suffix /\
        source i pi src prefix write /\ led i H write /\
        source i pi (rho,Running resume stack (State changed (next s))) suffix dst /\
        map_at T_divisions [] g s p /\ assign b (memory s) loc w = Some changed /\
        fetch changed p <> Some (map_value T_divisions []) /\
        builder_write a [] s b loc w /\ (path loc = [] \/ path loc = [PField F_divisions_]))).
Proof.
  intros i sigma own h k ret K M c pc pl ps goal facts kind current q first count fc fl
    run start initial Ow Client ReadC ReadP ReadL v a p call after K' src
    pi es tau nextk frames held entry N d key dst Run Next.
  destruct (builder_birth i sigma own h k ret K M c pc pl ps goal facts kind current q first count fc fl
    Client ReadC ReadP ReadL) as (pre & old & Paid & _ & _ & _ & Walk & Begin & _ & Here & _ & Link & _).
  set (saved := NativeUnrBufferClient.declared v old).
  exists pre,saved. split; [exact Paid|]. split; [exact Walk|]. split; [exact Here|]. split; [exact Link|].
  split; [eapply course_app; [exact (proj1 (Begin pi))|exact Run]|].
  destruct (stable_calls i pi (first_site a) saved 0 Leaf [] 0 sigma own (fun _ => call) K'
    (memory after) (next after) (Normal (RVal VUnit)) es tau held entry nextk frames N d key Ow Here Link Run Next)
    as [Done|[[Diff (prefix & suffix & rho & stack & s & b & loc & w & resume & changed & g &
         Eq & Prefix & Suffix & Map & Put & Lost & Root & Hit)]|Bad]].
  - now left.
  - right. right. split; [exact Diff|].
    destruct Here as (_ & (G & Lead & _) & _).
    destruct (NativeUnrBufferEvidence.course_led _ _ _ _ _ Prefix _ Lead) as [H Visit].
    pose proof (inspect_write i H rho stack s b loc w resume changed g [] a
      Ow Visit Map Put Lost Root Hit) as Shape.
    exists prefix,suffix,H,rho,stack,s,b,loc,w,resume,changed,g.
    refine (conj Eq (conj Prefix (conj Visit (conj Suffix (conj Map (conj Put (conj Lost (conj Shape _)))))))).
    destruct Shape as [_ [[Whole _]|[[Member _]|(j & rest & x & y & val & _ & Row & _)]]].
    + now left.
    + now right.
    + destruct j; discriminate.
  - now right; left.
Qed.
