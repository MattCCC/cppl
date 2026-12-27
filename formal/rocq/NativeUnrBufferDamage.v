(* Trace a failed projection test backwards to the first step that
   makes it fail on the suffix from argument installation. An absent
   projection passes the test, so moves can be excluded in this
   direction even when they remove part of a tree. *)
From Stdlib Require Import List Bool Arith Lia ZArith Relations.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxLogic
  NativeKernelEncoding NativeKernelSourceDispatch NativeUnrTarget
  NativeUnrMachine NativeUnrHost NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrScope
  NativeUnrBufferJoin NativeUnrBufferStack NativeUnrBufferDefinitions NativeUnrBufferActive
  NativeUnrBufferWorld NativeUnrBufferOrigins NativeUnrBufferCountOrigin NativeUnrBufferDirect
  NativeUnrBufferOperandOrigin NativeUnrBufferGeneration NativeUnrBufferRecovery
  NativeUnrBufferFactSubject NativeUnrBufferRepairShape NativeUnrBufferMoveView
  NativeUnrBufferReview NativeUnrBufferClosures NativeUnrBufferPlacement
  NativeUnrBufferStoreSites NativeUnrBufferConstruction.
From CppL Require NativeUnrBufferFields.
Local Open Scope nat_scope.

(* Retain the checked prefix, including the state at its far end. *)
Lemma first_loss : forall (A : Type) (R : relation A) (ok : A -> bool) u v,
  clos_refl_trans _ R u v -> ok u = true -> ok v = false ->
  exists x y, clos_refl_trans _ (fun a b => R a b /\ ok a = true) u x /\
    ok x = true /\ R x y /\ ok y = false /\ clos_refl_trans _ R y v.
Proof.
  intros A R ok u v Walk.
  assert (Cut : ok u = true ->
    clos_refl_trans _ (fun a b => R a b /\ ok a = true) u v /\ ok v = true \/
    exists x y, clos_refl_trans _ (fun a b => R a b /\ ok a = true) u x /\
      ok x = true /\ R x y /\ ok y = false /\ clos_refl_trans _ R y v).
  { induction Walk as [u v Edge|u|u w v First F Second S]; intro Start.
    - destruct (ok v) eqn:Final.
      + left. split; [now apply rt_step|reflexivity].
      + right. exists u,v. split; [apply rt_refl|].
        exact (conj Start (conj Edge (conj Final (rt_refl _ _ _)))).
    - left. exact (conj (rt_refl _ _ _) Start).
    - destruct (F Start) as [[Before Good]|(x & y & Along & Valid & Edge & Lost & Later)].
      + destruct (S Good) as [[After End]|(x & y & Along & Rest)].
        * left. exact (conj (rt_trans _ _ _ _ _ Before After) End).
        * right. exists x,y. exact (conj (rt_trans _ _ _ _ _ Before Along) Rest).
      + right. exists x,y. exact (conj Along (conj Valid (conj Edge (conj Lost
          (rt_trans _ _ _ _ _ Later Second))))). }
  intros Start End. destruct (Cut Start) as [[_ Good]|Loss]; [congruence|exact Loss].
Qed.

Definition holds_at q P (z : O.ghost * drawing) :=
  match O.store_of (snd (snd z)) with
  | Some s => qualifies P (fetch (memory s) q)
  | None => true
  end.

Definition before_loss i q P :=
  clos_refl_trans _ (fun u v => advances i u v /\ holds_at q P u = true).

Lemma followed_before : forall i q P u v, before_loss i q P u v -> follows i u v.
Proof.
  intros * Walk. induction Walk as [u v [Edge _]|u|u w v _ F _ S].
  - exact (rt_step _ _ _ _ Edge).
  - apply rt_refl.
  - exact (rt_trans _ _ _ _ _ F S).
Qed.

Lemma projection_changed : forall i q P u v, checking i -> owed i -> prefix_at i u ->
  root q < O.bound (world_at u) ->
  advances i u v -> holds_at q P u = true -> holds_at q P v = false ->
  exists G sigma b p w k K s N,
    u = (G,(sigma,Running (Write b p w k) K s)) /\
    v = (G,(sigma,Running k K (State N (next s)))) /\
    root p = root q /\ assign b (memory s) p w = Some N.
Proof.
  intros i q P [G [sigma x]] [H d] Check Ow Run Bound Edge Good Bad.
  unfold advances in Edge. cbn [fst snd] in Edge.
  destruct Edge as [-> (a & e & Step)].
  unfold stepping, pace in Step. cbn [snd] in Step.
  destruct (NativeUnrMachine.step _ _ _ _ _) as [[ev y]|] eqn:One; [|discriminate].
  injection Step as _ <-. unfold holds_at in Good,Bad. cbn [snd] in Good,Bad.
  destruct (O.store_of y) as [t|] eqn:There; [|discriminate].
  destruct (O.store_of x) as [s|] eqn:Here.
  2: { destruct x; [discriminate|discriminate|discriminate One]. }
  assert (Below : root q < next s).
  { destruct x as [| |[]]; try discriminate One; injection Here as <-; exact Bound. }
  pose proof (checking_progress _ _ _ _ _ Check Ow Run Here) as ([_ [Live _]] & _).
  destruct (step_progress _ _ _ _ _ _ _ _ _ Here There One Live) as [_ [_ Back]].
  destruct (lookup (root q) (memory t)) as [new|] eqn:R.
  2: { unfold fetch in Bad. rewrite R in Bad. discriminate. }
  destruct (Back _ _ Below R) as (old & L & _).
  rewrite <- (test_fetch _ _ _ _ L) in Good. rewrite <- (test_fetch _ _ _ _ R) in Bad.
  destruct (changed_cell _ _ _ _ _ _ _ _ _ _ _ _ One Here There Live L R ltac:(congruence))
    as (b & p & w & k & K & N & -> & Eq & Put & ->).
  exists G,sigma,b,p,w,k,K,s,N. exact (conj eq_refl (conj eq_refl (conj Eq Put))).
Qed.

Lemma loss_edge : forall i q P u v, checking i -> owed i -> prefix_at i u ->
  root q < O.bound (world_at u) -> root q < next (placed i) ->
  advances i u v -> holds_at q P u = true -> holds_at q P v = false ->
  exists G sigma p w k K s N,
    u = (G,(sigma,Running (Write false p w k) K s)) /\
    v = (G,(sigma,Running k K (State N (next s)))) /\
    root p = root q /\ assign false (memory s) p w = Some N.
Proof.
  intros * Check Ow Run Bound Low Edge Good Bad.
  destruct (projection_changed _ _ _ _ _ Check Ow Run Bound Edge Good Bad)
    as (G & sigma & b & p & w & k & K & s & N & -> & -> & Eq & Put).
  destruct b.
  - exfalso. pose proof (structural_fresh _ _ _ _ _ _ _ _ Check Ow Run). lia.
  - exists G,sigma,p,w,k,K,s,N. exact (conj eq_refl (conj eq_refl (conj Eq Put))).
Qed.

Lemma reviewed_loss : forall watch K s p w k q P N,
  @in_frames watch with_closures (Running (Write false p w k) K s) ->
  test P -> assign false (memory s) p w = Some N ->
  qualifies P (fetch (memory s) q) = true -> qualifies P (fetch N q) = false ->
  (member_store p /\ @constructor_root watch p) \/ (subscript_place p /\ exchange_at s false p w k).
Proof.
  intros * Frame Which Put Before After.
  destruct (reviewed_store _ _ _ _ _ _ _ Frame)
    as [[Flag _]|[[_ Field]|[(old & Read & Op)|Swap]]]; [discriminate|now left| |now right].
  destruct (nonstructural _ _ Op) as [[Leaf Same]|[_ ->]].
  - rewrite (leaf_qualifies q _ _ _ _ _ _ Which Read Put Leaf Same) in Before. congruence.
  - pose proof (move_preserves _ _ _ _ _ Which Read Put q Before). congruence.
Qed.

Lemma damaging_source : forall i G sigma K s p w k q P N,
  owed i -> led i G (sigma,Running (Write false p w k) K s) ->
  test P -> assign false (memory s) p w = Some N ->
  qualifies P (fetch (memory s) q) = true -> qualifies P (fetch N q) = false ->
  member_store p \/ exchange_at s false p w k.
Proof.
  intros * Ow Run Which Put Before After.
  destruct (reviewed_loss _ _ _ _ _ _ _ _ _ (frames_along _ _ _ Ow Run) Which Put Before After)
    as [[Field _]|[_ Swap]]; [now left|now right].
Qed.

Theorem argument_exchange : forall i G sigma K s p w k q P N,
  checking i -> owed i -> led i G (sigma,Running (Write false p w k) K s) ->
  argument_slot i q -> root p = root q -> test P -> assign false (memory s) p w = Some N ->
  qualifies P (fetch (memory s) q) = true -> qualifies P (fetch N q) = false ->
  (subscript_place p /\ exchange_at s false p w k).
Proof.
  intros * Check Ow Run Slot Root Which Put Good Bad.
  assert (Diff : ~ extends (memory s) N).
  { intro Ext. unfold assign in Put. destruct (lookup _ _) as [old|] eqn:Here; [|discriminate].
    unfold fetch in Good,Bad. rewrite <- Root, Here in Good.
    rewrite <- Root, (Ext _ _ Here) in Bad. congruence. }
  pose proof (changed_store _ _ _ _ _ _ _ _ _ Check Ow Run Put Diff) as Frame.
  destruct (reviewed_loss _ _ _ _ _ _ _ _ _ Frame Which Put Good Bad) as [[_ Fresh]|Swap]; [|exact Swap].
  change (next (placed i) <= root p) in Fresh.
  pose proof (argument_clock _ _ Check Ow Slot). lia.
Qed.

Definition damaging_write i q P endpt :=
  exists H tau c J G sigma p w k K s N,
    let start := (H,(tau,Running c J (placed i))) in
    let write := (G,(sigma,Running (Write false p w k) K s)) in
    let finish := (G,(sigma,Running k K (State N (next s)))) in
    led i H (snd start) /\ before_loss i q P start write /\ led i G (snd write) /\
    root p = root q /\ assign false (memory s) p w = Some N /\
    qualifies P (fetch (memory s) q) = true /\ qualifies P (fetch N q) = false /\
    advances i write finish /\ follows i finish endpt /\
    (subscript_place p /\ exchange_at s false p w k).

Theorem projection_loss : forall i G sigma c K s q P w, checking i -> owed i ->
  led i G (sigma,Running c K s) -> argument_slot i q -> test P ->
  fetch (memory s) q = Some w -> P w = false ->
  (forall z, fetch (memory (placed i)) q = Some z -> P z = true) ->
  damaging_write i q P (G,(sigma,Running c K s)).
Proof.
  intros * Check Ow Run Slot Which Read Bad Init.
  destruct (placement_cut _ _ _ Check Ow Run) as [Early|(H & tau & f & J & Start & Path)].
  - specialize (Init w (fetch_extends _ _ _ _ Read (Early s eq_refl))). congruence.
  - assert (Good : qualifies P (fetch (memory (placed i)) q) = true).
    { destruct (fetch (memory (placed i)) q) as [v|]; [exact (Init _ eq_refl)|reflexivity]. }
    assert (Lost : qualifies P (fetch (memory s) q) = false) by (now rewrite Read).
    destruct (first_loss _ (advances i) (holds_at q P) _ _ Path Good Lost)
      as (u & v & Earlier & Before & Edge & After & Rest).
    pose proof (argument_clock _ _ Check Ow Slot) as Low.
    destruct (suffix_later _ _ _ Check Ow (followed_before _ _ _ _ _ Earlier) Start) as [Le Later].
    destruct (loss_edge _ _ _ _ _ Check Ow Le (Nat.lt_le_trans _ _ _ Low (O.later_bound _ _ Later))
      Low Edge Before After) as (G' & sigma' & p & r & k & K' & s' & N & -> & -> & Root & Put).
    exists H,tau,f,J,G',sigma',p,r,k,K',s',N.
    refine (conj Start (conj Earlier (conj Le (conj Root (conj Put (conj Before
      (conj After (conj Edge (conj Rest _))))))))).
    exact (argument_exchange _ _ _ _ _ _ _ _ q P N Check Ow Le Slot Root Which Put Before After).
Qed.

(* Both alternatives precede the same oversized count. A subsequent
   recovery, even along a different continuation, is not used here. *)
Theorem reserve_damage_prefix : forall i G sigma p k K s m, checking i -> owed i ->
  NativeUnrBufferFields.reserve_target i G sigma p k K s m ->
  exists y path parent x after,
    linear i y path /\ argument_slot i parent /\ path x after /\
    (selector_write i path parent x \/
     exists q P, argument_slot i q /\ test P /\ damaging_write i q P x).
Proof.
  intros * Check Ow Target.
  destruct (reserve_requires_write _ _ _ _ _ _ _ _ Check Ow Target)
    as (q & v & h & y & path & parent & _ & _ & _ & _ & _ & Whole & Slot & _ &
      x & after & Here & [Select|[_ Damage]]).
  - exists y,path,parent,x,after. exact (conj Whole (conj Slot (conj Here (or_introl Select)))).
  - exists y,path,parent,x,after. refine (conj Whole (conj Slot (conj Here (or_intror _)))).
    destruct (damaged_projection _ _ Check Ow Damage)
      as (H & tau & c & J & t & b & w & P & -> & Arg & Kind & Read & Bad & Initial).
    exists b,P. refine (conj Arg (conj Kind _)).
    exact (projection_loss _ _ _ _ _ _ _ _ _ Check Ow (proj1 (proj1 Whole _ _ Here)) Arg Kind Read Bad Initial).
Qed.
