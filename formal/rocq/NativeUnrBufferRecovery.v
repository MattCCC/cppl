(* A discrepancy at an argument with a known property at exit must
   be repaired. Find the successful nonstructural Write that restores
   that property, in a continuation of the actual execution. *)
From Stdlib Require Import List Arith Bool Lia ZArith Relations.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeCxxLogic NativeKernelProgram NativeKernelEncoding NativeKernelSourceDispatch NativeUnrTarget
  NativeUnrMachine NativeUnrAdaptive NativeUnrHost NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrScope
  NativeUnrBufferJoin NativeUnrBufferStack NativeUnrBufferEndpoint NativeUnrBufferDefinitions
  NativeUnrBufferActive NativeUnrBufferUnwind NativeUnrBufferCountOrigin NativeUnrBufferRoots
  NativeUnrBufferLinks NativeUnrBufferEmplace NativeUnrBufferGeneration NativeUnrBufferOrigins.
From CppL Require NativeKernelCallerLifetime NativeUnrBufferEvidence NativeUnrBufferFactPath NativeUnrBufferLexical
  NativeUnrBufferSelected NativeUnrBufferOperandOrigin.
Import ListNotations.
Local Open Scope nat_scope.
Module Life := NativeKernelCallerLifetime.
Module Rows := NativeUnrBufferFactPath.
Local Abbreviation enter := (NativeUnrHost.entered captured).
Local Abbreviation open := (NativeUnrHost.opened captured).

Lemma changed_cell : forall E run apply pick x e y s t a old new,
  NativeUnrMachine.step E run apply pick x = Some (e,y) ->
  O.store_of x = Some s -> O.store_of y = Some t -> Life.live s ->
  lookup a (memory s) = Some old -> lookup a (memory t) = Some new -> old <> new ->
  exists b p w k K M, x = Running (Write b p w k) K s /\ root p = a /\
    assign b (memory s) p w = Some M /\ y = Running k K (State M (next s)).
Proof.
  intros E run apply pick [c K u|ex K u|o] e y s t a old new Step Here There Live L R Diff;
    cbn [NativeUnrMachine.step] in Step; [| |discriminate]; injection Here as ->.
  - destruct c; cbn [perform] in Step;
      repeat match type of Step with context [match ?v with _ => _ end] => destruct v eqn:? end;
      unfold wrong in Step; injection Step as <- <-; try discriminate There; injection There as <-;
      cbn [memory NativeUnrMachine.tick] in R; try congruence.
    + destruct (Nat.eq_dec a (root p)) as [Eq|Apart].
      * do 6 eexists. split; [reflexivity|]. split; [exact (eq_sym Eq)|]. split; [eassumption|reflexivity].
      * rewrite (NativeUnrBufferEvidence.assign_spares _ _ _ _ _ _ Heqo Apart) in R. congruence.
    + pose proof (Life.stacked_below _ _ Live _ _ L) as Below.
      cbn [born memory lookup] in R. rewrite (proj2 (Nat.eqb_neq _ _) (Nat.lt_neq _ _ Below)) in R. congruence.
    + pose proof (release_extends _ _ _ Live Heqo _ _ R). congruence.
  - unfold unwind in Step.
    repeat match type of Step with context [match ?v with _ => _ end] => destruct v eqn:? end;
      unfold wrong in Step; injection Step as <- <-; try discriminate There; injection There as <-;
      try congruence.
    pose proof (release_extends _ _ _ Live Heqo _ _ R). congruence.
Qed.

Section Recovery.
Variables (i : invocation) (a : nat) (P : cell -> bool).
Definition present x :=
  exists s c, O.store_of x = Some s /\ lookup a (memory s) = Some c /\ P c = true.

Definition repaired from :=
  exists H sigma p w k K s old new M,
    let start := (H,(sigma,Running (Write false p w k) K s)) in
    let finish := (H,(sigma,Running k K (State M (next s)))) in
    led i H (snd start) /\ follows i from start /\ root p = a /\
    lookup a (memory s) = Some old /\ P old = false /\
    assign false (memory s) p w = Some M /\ lookup a M = Some new /\ P new = true /\
    advances i start finish.

Lemma repaired_earlier : forall u v, advances i u v -> repaired v -> repaired u.
Proof.
  intros * Step (H & sigma & p & w & k & K & s & old & new & M & Le & Path & Rest).
  exists H,sigma,p,w,k,K,s,old,new,M. exact (conj Le (conj
    (rt_trans _ _ _ _ _ (rt_step _ _ _ _ Step) Path) Rest)).
Qed.

Lemma repair_edge : forall G sigma x e y pi s,
  checking i -> owed i -> led i G (sigma,x) -> O.store_of x = Some s ->
  a < next s -> a < next (placed i) ->
  NativeUnrMachine.step (replying (environment i) pi) enter open (sigma 0) x = Some (e,y) ->
  present y -> present x \/ repaired (G,(sigma,x)).
Proof.
  intros * Check Ow Run Here Bound Initial Step (t & new & There & R & Good).
  pose proof (checking_progress _ _ _ _ _ Check Ow Run Here) as ([_ [Live _]] & _).
  destruct (step_progress _ _ _ _ _ _ _ _ _ Here There Step Live) as [_ [_ Back]].
  destruct (Back _ _ Bound R) as (old & L & _).
  destruct (P old) eqn:Bad.
  - left. exists s,old. tauto.
  - right. destruct (changed_cell _ _ _ _ _ _ _ _ _ _ _ _ Step Here There Live L R ltac:(congruence))
      as (b & p & w & k & K & M & -> & Eq & Put & ->).
    destruct b.
    + exfalso. pose proof (structural_fresh _ _ _ _ _ _ _ _ Check Ow Run). lia.
    + injection There as <-. exists G,sigma,p,w,k,K,s,old,new,M.
      refine (conj Run (conj (rt_refl _ _ _) (conj Eq (conj L (conj Bad (conj Put
        (conj R (conj Good _)))))))).
      split; [reflexivity|]. exists (reply_at (environment i) 0),(ChangeCell false p w).
      unfold stepping, pace. cbn [fst snd NativeUnrMachine.step perform]. now rewrite Put.
Qed.

Lemma recover_along : forall pi Q x y,
  leads (replying (environment i) pi) enter open Q x y ->
  checking i -> owed i -> a < next (placed i) -> present y ->
  forall G sigma s, led i G (sigma,x) -> O.store_of x = Some s -> a < next s ->
    present x \/ repaired (G,(sigma,x)).
Proof.
  intros pi Q x y Path. induction Path as [Q x H|Q x y [pick [ev [z Start]]] All IH];
    intros Check Ow Low Final G sigma s Run Here Bound; [now left|].
  destruct (progress (replying (environment i) pi) enter open (sigma 0) x)
    as [[o ->]|(e & u & Step)]; [discriminate Start|].
  assert (Edge : stepping i (pi (count (sigma,x))) (sigma,x) =
       Some (e,(rest_of x sigma,u))).
  { change (on drawing reply event count (stepping i) pi (sigma,x) = Some (e,(rest_of x sigma,u))).
    unfold stepping. rewrite pace_on. cbn [fst snd]. now rewrite Step. }
  assert (Next : led i (ghosted G x) (rest_of x sigma,u)).
  { exact (LedNext _ _ _ _ _ _ Run Edge). }
  destruct (O.store_of u) as [t|] eqn:There.
  2: { destruct (leads_run _ _ _ _ _ _ (All _ _ _ Step)) as (es & Steps & _).
       destruct u as [| |[]]; try discriminate.
       all: apply stopped_rests in Steps as [_ ->]; destruct Final as (t & c & Eq & _); discriminate. }
  pose proof (checking_progress _ _ _ _ _ Check Ow Run Here) as ([_ [Live _]] & _).
  pose proof (proj1 (step_progress _ _ _ _ _ _ _ _ _ Here There Step Live)) as Later.
  destruct (IH _ _ _ Step Check Ow Low Final _ _ _ Next There (Nat.lt_le_trans _ _ _ Bound Later))
    as [Done|LaterWrite].
  - exact (repair_edge _ _ _ _ _ _ _ Check Ow Run Here Bound Low Step Done).
  - right. eapply repaired_earlier; [|exact LaterWrite]. split; [reflexivity|now exists (pi (count (sigma,x))),e].
Qed.
End Recovery.

Theorem recover_argument : forall i G sigma x s a c initial (P : cell -> bool),
  checking i -> owed i -> led i G (sigma,x) -> O.store_of x = Some s ->
  (forall o, x <> Stopped o) -> a < next (placed i) ->
  lookup a (memory s) = Some c -> lookup a (memory (placed i)) = Some initial ->
  P c = false -> P initial = true -> repaired i a P (G,(sigma,x)).
Proof.
  intros * Check Ow Run Here Open Low L R Bad Good.
  destruct (checking_progress _ _ _ _ _ Check Ow Run Here) as ([_ [Live _]] & pi & End).
  destruct End as [(y & Course & Final)|Exit].
  - assert (Win : present a P y).
    { destruct y; [| |contradiction].
      all: destruct Final as [Eq _]; eexists _,initial; split; [reflexivity|];
        rewrite Eq; now split. }
    destruct (recover_along i a P pi _ _ _ Course Check Ow Low Win G sigma s Run Here
      (Life.stacked_below _ _ Live _ _ L)) as [(t & b & S & Found & Valid)|Repair]; [|exact Repair].
    rewrite Here in S. injection S as <-. congruence.
  - assert (Ext : extends (memory s) (memory (placed i))).
    { destruct x as [| |o]; [| |contradiction (Open o eq_refl)];
        injection Here as ->; exact (proj1 Exit). }
    specialize (Ext _ _ L). congruence.
Qed.

Lemma original_placed : forall i a, checking i -> owed i -> a < next (placed i) ->
  lookup a (memory (placed i)) = Rows.initial_cell i a.
Proof.
  intros * Check Ow Low. unfold Rows.initial_cell.
  destruct (installed_cells _ _ (checking_trees i Check Ow) _ _ Low) as [[B Eq]|[B _]].
  - now rewrite (proj2 (Nat.ltb_lt _ _) B).
  - now rewrite (proj2 (Nat.ltb_ge _ _) B).
Qed.

(* A missing projection is harmless for this test. If it disappears
   between observation and exit, we still obtain the write that made
   it disappear. *)
Definition tests_at q (P : value -> bool) c :=
  if current q c then
    match path_get (NativeCxxValue.path q) (contents c) with
    | Some v => P v
    | None => true
    end
  else true.

Lemma recover_projection : forall i G sigma c K s q v (P : value -> bool),
  checking i -> owed i -> led i G (sigma,Running c K s) ->
  argument_slot i q -> fetch (memory s) q = Some v -> P v = false ->
  (forall w, fetch (memory (placed i)) q = Some w -> P w = true) ->
  repaired i (root q) (tests_at q P) (G,(sigma,Running c K s)).
Proof.
  intros * Check Ow Run Slot Read Bad End.
  pose proof (argument_clock _ _ Check Ow Slot) as Low.
  unfold fetch in Read. destruct (lookup _ _) as [old|] eqn:Here; [|discriminate].
  destruct (checking_generation _ _ _ _ _ _ _ Check Ow Run eq_refl ltac:(discriminate) Low Here)
    as (initial & Last & _).
  refine (recover_argument _ _ _ _ _ _ _ _ _ Check Ow Run eq_refl ltac:(discriminate)
    Low Here Last _ _).
  - unfold tests_at. destruct (current _ _); [now rewrite Read|discriminate].
  - unfold fetch in End. rewrite Last in End. unfold tests_at.
    destruct (current q initial); [|reflexivity].
    destruct (path_get _ (contents initial)); [apply End; reflexivity|reflexivity].
Qed.

Theorem recover_incoming : forall i G sigma c K s q v (P : value -> bool),
  checking i -> owed i -> led i G (sigma,Running c K s) ->
  argument_slot i q -> fetch (memory s) q = Some v ->
  (forall w, incoming i w -> P w = true) -> P v = false ->
  repaired i (root q) (tests_at q P) (G,(sigma,Running c K s)).
Proof.
  intros * Check Ow Run Slot Read All Bad.
  refine (recover_projection _ _ _ _ _ _ _ _ P Check Ow Run Slot Read Bad _).
  intros w End. apply All. eapply Rows.original_slot; [exact Check|exact Ow|exact Slot| |exact End].
  exact (original_placed _ _ Check Ow (argument_clock _ _ Check Ow Slot)).
Qed.

Definition facts_kind v :=
  match v with VVec (RClass cl) _ => Pos.eqb cl C_ArithmeticFact | _ => false end.

Lemma placed_rows_kind : forall i q, checking i -> owed i -> argument_slot i q ->
  forall w, fetch (memory (placed i)) (NativeCxxValue.member q F_facts) = Some w ->
    facts_kind w = true.
Proof.
  intros * Check Ow Parent w Last. destruct (parent_read _ _ _ _ Last) as (u & Top & _).
  pose proof (Rows.original_slot _ _ _ _ Check Ow Parent
    (original_placed _ _ Check Ow (argument_clock _ _ Check Ow Parent)) Top) as Good.
  destruct (Rows.shaped_rows _ _ _ _ Good Top _ Last) as [xs ->]. reflexivity.
Qed.

Theorem recover_rows : forall i target path p,
  checking i -> owed i -> NativeUnrBufferOperandOrigin.linear i target path ->
  argument_slot i p -> Rows.field_changed i path p ->
  exists a q h K s v G sigma after,
    let r := NativeCxxValue.member q F_facts in
    let x := (G,(sigma,Running (Load r h) K s)) in
    NativeUnrBufferLexical.from_node (NativeUnrBufferOperandOrigin.on_path path) p a (Some q) /\
    path x after /\ fetch (memory s) r = Some v /\ facts_kind v = false /\
    repaired i (root p) (tests_at r facts_kind) x.
Proof.
  intros * Check Ow [Along _] Slot
    (a & q & h & K & s & v & Chosen & (G & sigma & after & There) & Read & Bad & _).
  pose proof (Rows.node_projection _ _ _ _ Chosen) as Proj.
  pose proof (NativeUnrBufferSelected.projected_slot _ _ _ Slot Proj) as Parent.
  pose proof (proj1 (Along _ _ There)) as Run.
  assert (Fail : facts_kind v = false).
  { destruct v; try reflexivity. match goal with t : rty |- _ => destruct t; try reflexivity end.
    apply Pos.eqb_neq. intro Eq. subst. eapply Bad. reflexivity. }
  exists a,q,h,K,s,v,G,sigma,after.
  refine (conj Chosen (conj There (conj Read (conj Fail _)))).
  rewrite <- (proj1 Proj).
  refine (recover_projection _ _ _ _ _ _ (NativeCxxValue.member q F_facts) v facts_kind Check Ow Run _ Read Fail _).
  - eapply NativeUnrBufferSelected.projected_slot; [exact Parent|].
    split; [reflexivity|]. exists [PField F_facts]. reflexivity.
  - exact (placed_rows_kind _ _ Check Ow Parent).
Qed.
