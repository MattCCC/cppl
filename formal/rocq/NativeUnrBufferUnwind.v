(* Force a storage failure at a growing reserve. Its exit determines
   caller sizes even across Scope::~Scope. Without a fuel cleanup we
   recover the caller's exact memory. *)
From Stdlib Require Import List Bool ZArith Arith.
From CppL Require Import NativeExecution NativeCxxInteger NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeCxxLogic NativeKernelEncoding NativeKernelAcceptance NativeKernelProgram NativeKernelSourceDispatch NativeUnrTarget NativeUnrMachine NativeUnrHost
  NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrScope NativeUnrBufferJoin NativeUnrBufferCalls
  NativeUnrBufferEnd NativeUnrBufferReserve NativeUnrBufferSimple NativeUnrBufferEndpoint NativeUnrBufferStack NativeUnrBufferReview
  NativeUnrBufferClosures NativeUnrBufferDefinitions NativeUnrBufferActive NativeUnrBufferAgreement
  NativeUnrEntry NativeUnrBufferGuarded NativeUnrBufferElement NativeUnrBufferRoots NativeUnrBufferHandlers
  NativeUnrBufferDimensions NativeUnrBufferFuel.
From CppL Require NativeUnrBufferEvidence.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation enter := (NativeUnrHost.entered captured).
Local Abbreviation open := (NativeUnrHost.opened captured).

Lemma finished_trace : forall E (P : list event -> Prop) x o es t e,
  leads E enter open P x (Stopped o) -> runs E enter open x es (Stopped (Raised t e)) ->
  P es /\ o = Raised t e.
Proof.
  intros * L Run. destruct (leads_run _ _ _ _ _ _ (leads_along _ _ _ _ _ _ L _ _ Run))
    as (fs & R & F). destruct (stopped_rests _ _ _ _ _ _ R) as [-> Eq].
  injection Eq as ->. rewrite app_nil_r in F. auto.
Qed.

Theorem checking_raised : forall i G sigma t ex, checking i -> owed i ->
  led i G (sigma,Stopped (Raised t ex)) -> memory t = memory (store_at i).
Proof.
  intros i G sigma t ex Check Ow Run. pose proof (checking_ready _ Check Ow) as Ready.
  destruct (led_reaches _ _ _ Ready Run) as (start & pi & R).
  destruct (reaches_runs _ _ _ _ _ _ R) as (es & Prefix).
  destruct i as [c im|x|c im|x]; try contradiction.
  - destruct (check_every c im pi Ready) as (o & L & _).
    destruct (finished_trace _ _ _ _ _ _ _ L Prefix) as [F ->]. exact (proj1 (proj1 F)).
  - destruct (check_gap_every c im pi (proj1 Ready) (proj2 Ready)) as (o & L & _).
    destruct (finished_trace _ _ _ _ _ _ _ L Prefix) as [F ->]. exact (proj1 (proj1 F)).
Qed.

Definition original i K s :=
  skipn (List.length (automatics K)) (memory s) = memory (store_at i).

Lemma death_return : forall p, enter 88 [RLoc p] = Return (RVal VUnit).
Proof. intro p. rewrite (entered_member 88 death _ death_marked). reflexivity. Qed.

Lemma unwind_cell : forall a K i s t, release a s = Some t ->
  original i K t -> original i (Automatic a :: K) s.
Proof.
  intros a K i [M n] t R. unfold release in R. cbn [memory] in R.
  destruct M as [|[b cl] M]; [discriminate|]. destruct (Nat.eqb a b); [|discriminate].
  injection R as <-. exact (fun H => H).
Qed.

Section Unwind.
Variable i : invocation.
Local Abbreviation respond := (reply_at (environment i) 0).

Lemma unwound_one : forall G sigma ex K s ev x, led i G (sigma,Unwound ex K s) ->
  unwind ex K s = (ev,x) -> led i (ghosted G (Unwound ex K s)) (sigma,x).
Proof.
  intros * Run Step. refine (LedNext i _ _ respond ev _ Run _).
  unfold stepping, pace. cbn [fst snd NativeUnrMachine.step]. rewrite Step. reflexivity.
Qed.

Lemma cleanup_step : forall G sigma ex p K s,
  led i G (sigma,Unwound ex (Destructor (Invoke 88 [RLoc p] (fun _ => Cleaned)) :: K) s) ->
  exists H, led i H (sigma,Unwound ex K s).
Proof.
  intros * Run. pose proof (unwound_one _ _ _ _ _ _ _ Run eq_refl) as L.
  pose proof (LedNext i _ _ respond (Action Control)
    (sigma,Running (enter 88 [RLoc p]) (Caller (fun _ => Cleaned) :: Unwinding ex :: K) s) L eq_refl) as Entry.
  rewrite death_return in Entry.
  pose proof (LedNext i _ _ respond (Action Control)
    (sigma,Running Cleaned (Unwinding ex :: K) s) Entry eq_refl) as Return.
  eexists. exact (LedNext i _ _ respond (Action Destroy) (sigma,Unwound ex K s) Return eq_refl).
Qed.

Definition dimensions_at_entry K s :=
  forall q, ~ In (root q) (automatics K) ->
  dimension (fetch (memory s) q) = dimension (fetch (memory (store_at i)) q).

Definition restored K s :=
  (Forall passes K -> original i K s) /\ dimensions_at_entry K s.

Lemma restore_frame : forall f K s, automatics (f :: K) = automatics K ->
  restored K s -> restored (f :: K) s.
Proof.
  intros f K s Same [Old Sizes]. unfold restored. unfold original in *. unfold dimensions_at_entry in *.
  rewrite Same. split; [intro P; exact (Old (Forall_inv_tail P))|exact Sizes].
Qed.

Lemma restore_cell : forall a K s t, release a s = Some t ->
  restored K t -> restored (Automatic a :: K) s.
Proof.
  intros a K s t R [Old Sizes]. split.
  - intro P. exact (unwind_cell _ _ _ _ _ R (Old (Forall_inv_tail P))).
  - intros q Outside. cbn [automatics In] in Outside.
    assert (Apart : root q <> a) by (intro Eq; apply Outside; left; symmetry; exact Eq).
    specialize (Sizes q (fun InK => Outside (or_intror InK))).
    unfold fetch in Sizes. rewrite (NativeUnrBufferEvidence.release_spares _ _ _ _ R Apart) in Sizes.
    exact Sizes.
Qed.

Theorem unwind_restore : forall K, Forall handler_or_cleanup K -> forall G sigma ex s,
  checking i -> owed i -> storage_failure ex = true ->
  led i G (sigma,Unwound ex K s) -> restored K s.
Proof.
  intros K Pass. induction Pass as [|f K F _ IH]; intros G sigma ex s Check Ow Failure Run.
  - pose proof (checking_raised _ _ _ _ _ Check Ow (unwound_one _ _ _ _ _ _ _ Run eq_refl)) as End.
    split; [exact (fun _ => End)|]. intros q _. now rewrite End.
  - destruct f.
    + destruct (release a s) as [t|] eqn:R.
      * eapply restore_cell; [exact R|]. eapply IH; [exact Check|exact Ow|exact Failure|].
        eapply unwound_one; [exact Run|]. cbn [unwind]. rewrite R. reflexivity.
      * exfalso. eapply (checking_safe i _ (sigma,Stopped Undefined) Check Ow); [|left; reflexivity].
        eapply unwound_one; [exact Run|]. cbn [unwind]. rewrite R. reflexivity.
    + specialize (F ex Failure). apply restore_frame; [reflexivity|]. eapply IH; [exact Check|exact Ow|exact Failure|].
      eapply unwound_one; [exact Run|]. cbn [unwind]. rewrite F. reflexivity.
    + exact (False_rect _ (checking_safe _ _ _ Check Ow
        (unwound_one _ _ _ _ _ _ _ Run eq_refl) (or_intror eq_refl))).
    + destruct F as (j & p & [-> | ->] & ->).
      * destruct (cleanup_step _ _ _ _ _ _ Run) as [H Back].
        apply restore_frame; [reflexivity|]. exact (IH H sigma ex s Check Ow Failure Back).
      * destruct (fuel_discharged i Check Ow ex p K s (ex_intro _ G (ex_intro _ sigma Run)))
          as (t & Same & H & sigma' & Back).
        split.
        -- intro P. destruct (Forall_inv P) as [q Eq]. discriminate.
        -- intros q Outside. rewrite (Same q). exact (proj2 (IH H sigma' ex t Check Ow Failure Back) q Outside).
    + exact (False_rect _ (checking_safe _ _ _ Check Ow
        (unwound_one _ _ _ _ _ _ _ Run eq_refl) (or_intror eq_refl))).
    + apply restore_frame; [reflexivity|].
      exact (IH _ _ ex s Check Ow Failure (unwound_one _ _ _ _ _ _ _ Run eq_refl)).
    + apply restore_frame; [reflexivity|].
      exact (IH _ _ ex s Check Ow Failure (unwound_one _ _ _ _ _ _ _ Run eq_refl)).
Qed.

Theorem unwind_original : forall K, Forall passes K -> forall G sigma ex s,
  checking i -> owed i -> storage_failure ex = true ->
  led i G (sigma,Unwound ex K s) -> original i K s.
Proof.
  intros K P G sigma ex s Check Ow Fail Run.
  assert (Exit : Forall handler_or_cleanup K).
  { apply Forall_forall. intros f InK. pose proof (proj1 (Forall_forall _ _) P _ InK) as Case.
    destruct f; try exact Case. destruct Case as [p ->]. exists 88%positive, p. auto. }
  exact (proj1 (unwind_restore _ Exit _ _ _ _ Check Ow Fail Run) P).
Qed.
End Unwind.

(* The clock of this request has not been consumed by the prefix.
   led permits a fresh answer here. No earlier branch is replayed. *)
Definition decline (_ : nat) : reply :=
  Reply 0 (fun z => z) true (fun _ _ => true) 0 (Z.le_refl 0).

Lemma reserve_denied : forall E op t n z, (Z.of_nat n < z)%Z ->
  exists ex, serve (replying E decline) op 0 [Reserve t n z] = Some ex.
Proof.
  intros E op t n z Bigger. cbn [serve demand_of].
  destruct (Z.ltb _ _) eqn:Limit; [eexists; reflexivity|].
  assert (Lt : (room (replying E decline) op t n < z)%Z).
  { unfold room. eapply Z.le_lt_trans; [apply Z.le_min_l|].
    cbn [spare replying r_spare decline]. now rewrite Z.add_0_r. }
  rewrite (proj2 (Z.leb_gt _ _) Lt). lazymatch goal with
  | |- exists _, (if ?b then _ else _) = _ => destruct b; eexists; reflexivity
  end.
Qed.

Lemma reserve_exception : forall i p s m t xs ex,
  fetch (memory s) p = Some (VVec t xs) ->
  serve (replying (environment i) decline) (next s) 0
    [Reserve t (List.length xs) (convert (KU 64) (Z.of_nat m))] = Some ex ->
  comes_back i decline 95 [RLoc p;RVal (VSize m)] s (Raised (tick s) ex).
Proof.
  intros i p s m t xs ex Vec Refused.
  refine (deed_back i decline 95 reserve_mark [RVal (VSize m)] (DReserve (RVal (VSize m))) p _ _
    reserve_marked eq_refl (ex_intro _ t (ex_intro _ xs Vec)) _).
  cbn [operation_of NativeCxxMachine.call_method NativeCxxMachine.located].
  unfold NativeCxxMachine.chain. cbn [NativeCxxMachine.read NativeCxxMachine.ret VSize].
  unfold NativeCxxMachine.load. rewrite Vec.
  cbn [VSize]. unfold acquire. rewrite Refused. reflexivity.
Qed.

Theorem growing_restore : forall i G sigma p k K s m t xs, checking i -> owed i ->
  led i G (sigma,Running (Invoke 95 [RLoc p;RVal (VSize m)] k) K s) ->
  fetch (memory s) p = Some (VVec t xs) ->
  (Z.of_nat (List.length xs) < convert (KU 64) (Z.of_nat m))%Z ->
  restored i K s.
Proof.
  intros i G sigma p k K s m t xs Check Ow Run Vec Bigger.
  destruct (reserve_denied (environment i) (next s) t _ _ Bigger) as [ex Fail].
  destruct (reserve_exception i p s m t xs ex Vec Fail sigma k K) as (es & (_ & _ & Back) & _).
  destruct (entered_led i decline _ _ _ _ _ _ _ Run eq_refl) as (H & InCall & _).
  destruct (Back H InCall) as (H' & Thrown & _).
  exact (unwind_restore i K (exit_frames _ _ _ _ _ _ Ow Run) H' sigma ex (tick s) Check Ow
    (serve_kind _ _ _ _ _ Fail) Thrown).
Qed.

Theorem growing_original : forall i G sigma p k K s m t xs, checking i -> owed i ->
  led i G (sigma,Running (Invoke 95 [RLoc p;RVal (VSize m)] k) K s) ->
  fetch (memory s) p = Some (VVec t xs) ->
  (Z.of_nat (List.length xs) < convert (KU 64) (Z.of_nat m))%Z ->
  Forall passes K -> original i K s.
Proof.
  intros i G sigma p k K s m t xs Check Ow Run Vec Bigger Pass.
  exact (proj1 (growing_restore _ _ _ _ _ _ _ _ _ _ Check Ow Run Vec Bigger) Pass).
Qed.

Definition above base x :=
  match x with
  | Running _ K _ | Unwound _ K _ => Forall (Nat.le base) (automatics K)
  | Stopped _ => True
  end.

Lemma above_step : forall base G x E pick ev y, history base G x -> above base x ->
  NativeUnrMachine.step E enter open pick x = Some (ev,y) -> above base y.
Proof.
  intros base G [c K s|ex K s|o] E pick ev y [H [_ [Lost|[Bound _]]]] A Step;
    try solve [destruct Lost; discriminate]; try discriminate.
  all: cbn [NativeUnrMachine.step] in Step; cbn [above] in A.
  - destruct c; cbn [perform] in Step;
      repeat match type of Step with context [match ?v with _ => _ end] => destruct v eqn:? end;
      unfold wrong in Step; injection Step as _ <-; cbn [above automatics];
      try exact I; try exact A; try solve [exact (Forall_inv_tail A)].
    + constructor; assumption.
    + destruct f; try exact A. destruct H as (_ & fresh & [No _] & _). contradiction.
  - unfold unwind in Step.
    repeat match type of Step with context [match ?v with _ => _ end] => destruct v eqn:? end;
      unfold wrong in Step; injection Step as _ <-; cbn [above automatics];
      try exact I; try exact A; exact (Forall_inv_tail A).
Qed.

Theorem checking_above : forall i G d, checking i -> owed i -> led i G d ->
  above (next (store_at i)) (snd d).
Proof.
  intros i G d Check Ow Run. induction Run as [sigma|G d a e y Run IH Step]; [constructor|].
  unfold stepping, pace in Step.
  destruct (NativeUnrMachine.step _ _ _ _ _) as [[ev x]|] eqn:One; [|discriminate].
  injection Step as <- <-. exact (above_step _ _ _ _ _ _ _ (checking_history _ _ _ Check Ow Run) IH One).
Qed.

Lemma fresh_extends : forall (ns : list nat) R M N base, map fst M = ns ++ R ->
  skipn (List.length ns) M = N -> Forall (Nat.le base) ns -> below base N -> extends N M.
Proof.
  induction ns as [|a ns IH]; intros R M N base Names Rest New Old.
  - cbn [skipn List.length] in Rest. subst. apply extends_refl.
  - destruct M as [|[b cl] M]; [discriminate|]. injection Names as <- Names.
    eapply extends_cons; [exact (IH _ _ _ _ Names Rest (Forall_inv_tail New) Old)|exact Old|exact (Forall_inv New)].
Qed.

Lemma initial_below : forall i, checking i -> owed i ->
  below (next (store_at i)) (memory (store_at i)).
Proof.
  intros i Check Ow a cl L.
  exact (checking_below _ Check Ow a (in_map fst _ _ (NativeUnrBufferAgreement.lookup_in _ _ _ L))).
Qed.

Theorem original_extends : forall i G sigma c K s, checking i -> owed i ->
  led i G (sigma,Running c K s) -> original i K s -> extends (memory (store_at i)) (memory s).
Proof.
  intros i G sigma c K s Check Ow Run Rest.
  exact (fresh_extends (automatics K) _ _ _ _ (prefix_names i G _ Ow Run) Rest
    (checking_above i G _ Check Ow Run) (initial_below i Check Ow)).
Qed.

(* The address can be anchored after parameter installation. Its
   version need not be the same as the one on the caller's place. *)
Definition under_argument i q :=
  exists p suffix, (In (RLoc p) (arguments i) \/ In (RMove p) (arguments i)) /\
    root q = root p /\ NativeCxxValue.path q = NativeCxxValue.path p ++ suffix.

Lemma checked_argument_at : forall detail i p, checking i -> owed i ->
  (In (RLoc p) (arguments i) \/ In (RMove p) (arguments i)) ->
  exists v, fetch (memory (store_at i)) p = Some v /\ checked_value detail i v.
Proof.
  intros detail i p Check Ow Here.
  pose proof (proj1 (Forall_forall _ _) (checking_shapes detail i Check Ow)) as All.
  destruct Here as [Loc|Move].
  - destruct (All _ Loc) as (v & A & T). exists v. split; [|exact T].
    exact (proj2 (proj2 (proj2 (installed _ _ _ (initial_below _ Check Ow) A)))).
  - destruct (All _ Move) as (v & A & T). exists v. split; [|exact T].
    exact (proj2 (proj2 (proj2 (installed _ _ _ (initial_below _ Check Ow) A)))).
Qed.

Lemma argument_at : forall i p, checking i -> owed i ->
  (In (RLoc p) (arguments i) \/ In (RMove p) (arguments i)) ->
  exists v, fetch (memory (store_at i)) p = Some v /\ incoming i v.
Proof. exact (checked_argument_at false). Qed.

Lemma below_argument : forall i M q parent, checking i -> owed i ->
  extends (memory (store_at i)) M -> under_argument i q ->
  fetch M q = Some parent -> incoming i parent.
Proof.
  intros i M q parent Check Ow Ext (p & suffix & Here & Root & Path) Read.
  destruct (argument_at _ _ Check Ow Here) as (v & F & T).
  pose proof (fetch_extends _ _ _ _ F Ext) as Arg.
  unfold fetch in Arg, Read. rewrite Root, Path in Read.
  destruct (lookup _ M) as [cl|]; [|discriminate].
  destruct (current p cl), (current q cl); try discriminate.
  rewrite path_get_app, Arg in Read. exact (incoming_part _ _ _ _ T Read).
Qed.

Lemma parent_read : forall M q f v, fetch M (NativeCxxValue.member q f) = Some v ->
  exists parent, fetch M q = Some parent /\ step_get (PField f) parent = Some v.
Proof.
  intros M q f v. unfold fetch, NativeCxxValue.member, current. cbn [root version NativeCxxValue.path].
  destruct (lookup _ M) as [c|]; [|discriminate].
  destruct (match version q with Some g => Nat.eqb g (generation c) | None => true end); [|discriminate].
  rewrite path_get_app. destruct (path_get _ _) as [parent|]; [|discriminate].
  cbn [path_get]. destruct (step_get _ _) as [w|] eqn:H; [|discriminate].
  intro Eq. injection Eq as <-. exists parent. split; reflexivity || assumption.
Qed.

Lemma outside_automatics : forall i G sigma c K s b, checking i -> owed i ->
  led i G (sigma,Running c K s) -> under_argument i b -> ~ In (root b) (automatics K).
Proof.
  intros i G sigma c K s b Check Ow Run (p & suffix & Here & Root & _) Local.
  destruct (argument_at _ _ Check Ow Here) as (v & Read & _).
  pose proof (fetch_root _ _ _ _ Read (initial_below _ Check Ow)) as Bound.
  rewrite Root in Local. exact (proj1 (Nat.lt_nge _ _) Bound
    (proj1 (Forall_forall _ _) (checking_above _ _ _ Check Ow Run) _ Local)).
Qed.

Theorem growing_argument : forall i G sigma p k K s q v m xs, checking i -> owed i ->
  led i G (sigma,Running (Invoke 95 [RLoc p;RVal (VSize m)] k) K s) ->
  fetch (memory s) p = Some (VVec (RClass C_Proposition) xs) ->
  fetch (memory s) (NativeCxxValue.member q F_facts) = Some v -> size_of v = Some m ->
  (Z.of_nat (List.length xs) < convert (KU 64) (Z.of_nat m))%Z ->
  under_argument i q ->
  NativeUnrKernelMembers.roomy (environment i) (RClass C_Proposition)
    (convert (KU 64) (Z.of_nat m)) = true.
Proof.
  intros i G sigma p k K s q v m xs Check Ow Run Vec Field Size More Under.
  pose proof (growing_restore _ _ _ _ _ _ _ _ _ _ Check Ow Run Vec More) as [_ Dims].
  specialize (Dims (NativeCxxValue.member q F_facts)
    (outside_automatics _ _ _ _ _ _ _ Check Ow Run Under)).
  rewrite Field in Dims. cbn [dimension] in Dims. rewrite Size in Dims.
  destruct (fetch (memory (store_at i)) (NativeCxxValue.member q F_facts)) as [w|] eqn:Read;
    [|discriminate].
  destruct (parent_read _ _ _ _ Read) as (parent & Top & Get).
  exact (incoming_room _ _ _ _ (below_argument _ _ _ _ Check Ow (extends_refl _) Under Top)
    Get (eq_sym Dims)).
Qed.

Definition unlocated_counts := forall i G sigma p k K s q v m xs, checking i -> owed i ->
  NativeUnrKernelMembers.fit (environment i) ->
  led i G (sigma,Running (Invoke 95 [RLoc p;RVal (VSize m)] k) K s) ->
  accounts (listed G) G -> NativeUnrBufferTags.tagged (listed G) (memory s) ->
  O.whole p -> active i G K s p ->
  fetch (memory s) p = Some (VVec (RClass C_Proposition) xs) ->
  fetch (memory s) (NativeCxxValue.member q F_facts) = Some v ->
  size_of v = Some m -> unaccounted i (memory s) m ->
  ((Z.of_nat (List.length xs) < convert (KU 64) (Z.of_nat m))%Z ->
   forall b w, fetch (memory s) (NativeCxxValue.member b F_facts) = Some w ->
    size_of w = Some m -> ~ under_argument i b) ->
  NativeUnrKernelMembers.roomy (environment i) (RClass C_Proposition)
    (NativeCxxInteger.convert (KU 64) (Z.of_nat m)) = true.

Theorem counts_after_unwind : remaining_counts <-> unlocated_counts.
Proof.
  split.
  - intros Space i G sigma p k K s q v m xs Check Ow Fit Run A T W Live Vec Field Size Bad _.
    exact (Space _ _ _ _ _ _ _ _ _ _ _ Check Ow Fit Run A T W Live Vec Field Size Bad).
  - intros Rest i G sigma p k K s q v m xs Check Ow Fit Run A T W Live Vec Field Size Bad.
    destruct (NativeUnrKernelMembers.roomy _ _ _) eqn:Room; [reflexivity|].
    rewrite <- Room. apply (Rest _ _ _ _ _ _ _ _ _ _ _ Check Ow Fit Run A T W Live Vec Field Size Bad).
    intros More b w Read Count Under.
    rewrite (growing_argument _ _ _ _ _ _ _ _ _ _ _ Check Ow Run Vec Read Count More Under) in Room.
    discriminate.
Qed.

Theorem stays_unwind : stays <-> client_access /\ unlocated_counts.
Proof. rewrite stays_roots, counts_after_unwind. reflexivity. Qed.

Theorem after_unwind : client_access -> unlocated_counts -> m7 host.
Proof. intros A U. exact (after_roots A (proj2 counts_after_unwind U)). Qed.
