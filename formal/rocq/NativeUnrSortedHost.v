(* The source host with the sorted-range requirement of [alg.merge].
   It has exactly the same starts and observations. A failed requirement
   takes a fault step here, even if the body would have ignored that pair. *)
From Stdlib Require Import List ZArith Bool Arith Lia.
From CppL Require Import NativeExecution NativeKernelOpenCaller NativeKernelOpenRefusal NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelProgram NativeKernelSourceDispatch NativeSourceOctets KernelEntry NativeObligations
  NativeUnrTarget NativeUnrScope NativeUnrMachine NativeUnrRealize NativeUnrWithin NativeUnrRun
  NativeUnrHost NativeUnrCalls NativeUnrClosed NativeUnrEveryPlatform NativeUnrAnswering
  NativeUnrRunWithin NativeUnrHostWithin NativeUnrPlatforms NativeUnrAdaptive.
From CppL Require NativeUnrLibrary.
Import ListNotations.
Local Open Scope nat_scope.
Module L := NativeUnrLibrary.

(* The argument works for any host that announces failure at a check.
   It leaves the host's starts alone. *)
Section Guard.
Variable H : semantics.
Variable valid : configuration H -> Prop.
Variable abort : configuration H -> configuration H.

Definition guarded : semantics := {|
  configuration := configuration H;
  start := start H;
  observe_arguments := observe_arguments H;
  transition := fun x e y =>
    (valid x /\ transition H x e y) \/ (~ valid x /\ e = Fault Library /\ y = abort x);
  observe_exit := observe_exit H |}.

Theorem failed_step : forall x, ~ valid x -> forall e y,
  transition guarded x e y <-> e = Fault Library /\ y = abort x.
Proof.
  intros x Bad e y. split; [intros [[Good _]|[_ D]]; [contradiction|exact D]|intros D; right; exact (conj Bad D)].
Qed.

Definition live (x : configuration H) :=
  exists f s es, start H source_octets f s /\ NativeUnrTarget.path H s es x.
Hypothesis safe : forall x, live x -> valid x.

Lemma live_start : forall f s, start H source_octets f s -> live s.
Proof. intros f s S. exists f, s, []. split; [exact S|constructor]. Qed.
Lemma live_next : forall x e y, live x -> transition H x e y -> live y.
Proof.
  intros x e y (f & s & es & S & P) T. exists f, s, (es ++ [e]). split; [exact S|].
  clear S. induction P as [s|s t u h es St P IH]; cbn [app].
  - exact (More H _ _ _ _ _ T (Here H _)).
  - econstructor; [exact St|exact (IH T)].
Qed.
Lemma on_live : forall x, live x -> forall e y, transition guarded x e y <-> transition H x e y.
Proof.
  intros x L e y. pose proof (safe x L) as OK. split.
  - intros [[_ T]|[Bad _]]; [exact T|contradiction].
  - intros T. left. exact (conj OK T).
Qed.
Theorem same_paths : forall x es y, live x ->
  (NativeUnrTarget.path guarded x es y <-> NativeUnrTarget.path H x es y).
Proof.
  intros x es y L. split; intro P; revert L; induction P as [x|x u y e es T P IH]; intro L; try constructor.
  - apply (proj1 (on_live x L e u)) in T. econstructor; [exact T|apply IH; eapply live_next; eassumption].
  - econstructor; [exact (proj2 (on_live x L e u) T)|apply IH; eapply live_next; eassumption].
Qed.
Definition meets (G : semantics) (Q : list event -> outcome state rv -> Prop) x :=
  Acc (successor G) x /\
  forall es y, NativeUnrTarget.path G x es y ->
    Forall NativeUnrTarget.defined es /\
    match observe_exit G y with
    | None => exists t, successor G t y
    | Some o => (forall t, ~ successor G t y) /\ Q es o
    end.
Lemma keeps : forall f x Q, start H source_octets f x -> meets H Q x -> meets guarded Q x.
Proof.
  intros f x Q Start [End All]. pose proof (live_start f x Start) as L. split.
  - clear Start All. induction End as [x _ IH]. constructor. intros y [e T].
    apply (proj1 (on_live x L e y)) in T. apply IH; [exists e; exact T|eapply live_next; eassumption].
  - intros es y P. apply (proj1 (same_paths x es y L)) in P. destruct (All es y P) as [D Out].
    split; [exact D|]. assert (Ly : live y) by (exists f, x, es; auto).
    change (observe_exit guarded y) with (observe_exit H y). destruct (observe_exit H y) as [o|].
    + split; [|exact (proj2 Out)]. intros t [e U]. apply (proj1 Out t). exists e. now apply (proj1 (on_live y Ly e t)).
    + destruct Out as (t & e & T). exists t, e. now apply (proj2 (on_live y Ly e t)).
Qed.
Theorem guarded_m7 : m7 H -> m7 guarded.
Proof.
  intros [M [Calls Gaps]]. split; [|split].
  - intros f Public. split; [exact (proj1 (M f Public))|]. intros x S.
    destruct (proj2 (M f Public) x S) as (i & O & F & R & C).
    exists i. exact (conj O (conj F (conj R (keeps f x (post i) S C)))).
  - intros c im x S O Call. exact (keeps entry_point x (callable_post c) S (Calls c im x S O Call)).
  - intros c im x S O Call. exact (keeps entry_point x
      (fun es o => refuses_gap c (Some o) /\ match o with Raised _ e => caused (open_machine c) es e | _ => True end)
      S (Gaps c im x S O Call)).
Qed.
End Guard.

(* The stationary guard holds on every prefix, not only in settled states.
   This also applies when the answering host chooses its own replies. *)
Theorem ready_checks : forall i, ready i -> forall es z,
  runs (environment i) (entered captured) (opened captured) (launched i (symbol i)) es z ->
  checked (environment i) (entered captured) (opened captured) z.
Proof.
  intros i R es z Run. destruct (ready_ends i R) as (o & N & Good & Ends).
  specialize (Ends N (le_n N)). unfold kernel in Ends. rewrite same_entered, same_opened in Run |- *.
  pose proof (checked_call _ _ _ _ _ _ _ (kernel_realized_within (environment i) N N (symbol i) (arguments i))
    (store_at i) o Ends) as C.
  destruct o; try contradiction; exact (proj2 (C es z Run)).
Qed.

Theorem answering_checks : forall i sigma pi d, ready i ->
  NativeUnrAdaptive.reaches drawing reply event count (stepping i) pi (begun i sigma) d ->
  checked (replying (environment i) pi) (entered captured) (opened captured) (snd d).
Proof.
  intros i sigma pi d R Re. destruct (reaches_runs _ _ _ _ _ _ Re) as [es Run].
  assert (Ready : ready (answered i pi)).
  { destruct i as [c im|x|c im|x].
    - apply supplied_every. exact R.
    - apply extendable_every. exact R.
    - split; [apply open_supplied_every; exact (proj1 R)|exact (proj2 R)].
    - split; [apply open_extendable_every; exact (proj1 R)|exact (proj2 R)]. }
  rewrite <- answered_environment. apply (ready_checks _ Ready es).
  rewrite answered_environment, symbol_answered, answered_launched. exact Run.
Qed.

Definition valid_source (x : situation) :=
  match x with
  | Entry _ _ _ _ => True
  | At d E _ _ y => checked E (entered d) (opened d) y
  end.
Definition fail_source (x : situation) :=
  match x with Entry _ _ _ _ => x | At d E sigma n _ => At d E sigma (S n) (Stopped Undefined) end.
Definition sorted_host := guarded source_host valid_source fail_source.

Theorem live_checked : forall x, live source_host x -> valid_source x.
Proof.
  intros x (f & s & es & B & P). destruct (beginnings f s B) as (i & sigma & -> & -> & O & M).
  unfold before_call in P. remember (Entry captured (symbol i) i sigma) as start eqn:A in P.
  destruct P as [s|s u x e es Move P]; subst s; [exact I|].
  destruct Move as [_ ->]. destruct (walked _ _ _ _ _ _ _ P) as (m & y & -> & Run).
  exact (ready_checks i (owed_history i O M) es y Run).
Qed.
Theorem sorted_paths : forall f s, start source_host source_octets f s -> forall es t,
  NativeUnrTarget.path sorted_host s es t <-> NativeUnrTarget.path source_host s es t.
Proof.
  intros f s B es t. exact (same_paths source_host valid_source fail_source live_checked s es t
    (live_start source_host f s B)).
Qed.
Theorem kernel_refined : m7 sorted_host.
Proof. exact (guarded_m7 source_host valid_source fail_source live_checked NativeUnrClosed.kernel_refined). Qed.

(* The guard on the actual load/load/load/inspection prefix. A failed
   comparison has a unique successor, even for an empty other range. *)
Section Inspection.
Variable d : dispatch.
Variable E : platform.
Variable sigma : nat -> nat.
Variable K : list frame.
Variable s : state.

Definition range_ok (less : place -> place -> L.prog bool) p n :=
  forall i j, i <= j -> j < n ->
    NativeUnrRealize.passes E (entered d) (opened d) s (L.pair_test less p j i (fun b => Return (RVal (VBool b)))).
Theorem inverted_pair : forall less p n i j es t, i <= j -> j < n ->
  runs E (entered d) (opened d)
    (Running (L.pair_test less p j i (fun b => Return (RVal (VBool b)))) [] s)
    es (Stopped (Returned t (RVal (VBool true)))) ->
  ~ range_ok less p n.
Proof.
  intros less p n i j es t I J Run Valid. specialize (Valid i j I J).
  inversion Valid as [v c _ All _]; subst. specialize (All _ _ Run). discriminate All.
Qed.

Definition here n c := At d E sigma n (Running c K s).
Theorem inspection_fault : forall n less p len k, ~ range_ok less p len ->
  forall e y, transition sorted_host (here n (L.inspect_range less p len k)) e y <->
    e = Fault Library /\ y = At d E sigma (S n) (Stopped Undefined).
Proof.
  intros n less p len k Bad e y. apply failed_step. intro Good. apply Bad.
  exact (proj1 (checked_range E (entered d) (opened d) less p len k K s) Good).
Qed.
Theorem inspection_passes : forall n less p len k, range_ok less p len ->
  transition sorted_host (here n (L.inspect_range less p len k)) (Action Access) (here (S n) (k tt)).
Proof.
  intros n less p len k Good. left. split.
  - exact (proj2 (checked_range E (entered d) (opened d) less p len k K s) Good).
  - eexists; split; reflexivity.
Qed.
Lemma vector_step : forall n p t xs k, fetch (memory s) p = Some (VVec t xs) ->
  transition sorted_host (here n (Load p k)) (Action Access) (here (S n) (k (VVec t xs))).
Proof.
  intros n p t xs k F. left. split; [exact I|].
  exists (Running (k (VVec t xs)) K s). split; [cbn [step perform]; now rewrite F |reflexivity].
Qed.

Definition tested (less : place -> place -> L.prog bool) p q (xs ys : list value) k :=
  L.inspect_range less p (List.length xs) (fun _ => L.inspect_range less q (List.length ys) k).
Theorem merge_tests : forall n less p q out t u v xs ys zs k,
  fetch (memory s) p = Some (VVec t xs) -> fetch (memory s) q = Some (VVec u ys) ->
  fetch (memory s) out = Some (VVec v zs) ->
  exists follow, NativeUnrTarget.path sorted_host
    (here n (L.merge less (RLoc p) (RLoc q) (RVal (VPtr (Some out))) k))
    [Action Access; Action Access; Action Access]
    (here (S (S (S n))) (tested less p q xs ys follow)).
Proof.
  intros n less p q out t u v xs ys zs k A B C. eexists.
  eapply More; [apply vector_step; exact A|]. eapply More; [apply vector_step; exact B|].
  eapply More; [apply vector_step; exact C|]. constructor.
Qed.
End Inspection.
