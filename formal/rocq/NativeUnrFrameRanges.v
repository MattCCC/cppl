(* Storage can be between headers while a member is running. Follow
   the current store, including a partially constructed replacement. *)
From Stdlib Require Import List ZArith Arith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeCxxHeap NativeCxxHeapLogic NativeCxxRepresentation NativeKernelFrameBuffer NativeKernelBufferRange
  NativeUnrTarget NativeUnrMachine NativeUnrAnswering NativeUnrBufferMachine
  NativeUnrBufferSource NativeUnrBufferHost NativeUnrBufferJoin NativeUnrKernelMembers NativeUnrBufferEndpoint
  NativeUnrTableNames NativeUnrFrameSpots NativeUnrFrameBlocks.
From CppL Require NativeUnrFrameHistory NativeUnrFramePlacement NativeUnrFrameInterior NativeUnrPublishedHeap.
Import ListNotations.
Local Open Scope nat_scope.

Local Abbreviation at_host E tau m x := ((E,(tau,NativeUnrBufferHost.inside m x)) : point).
Definition ranges E f x :=
  match x with
  | BRunning _ _ h | BUnwound _ _ h
  | BStopped (Returned h _) | BStopped (Raised h _) => backed E f h
  | BStopped _ => True
  end.
Definition current_store E f x := NativeUnrFrameInterior.disciplined x /\ ranges E f x.

Local Lemma through : forall E f b l h v g,
  object l -> backed E f h -> spot_assign b h l v = Some g -> backed E f g.
Proof.
  intros E f b l. induction l as [p|p|p|l IH]; intros h v g Valid Fits Put; [| | |eapply IH; eassumption].
  all: cbn [spot_assign] in Put;
    match type of Put with context [assign ?s ?M ?q ?w] =>
      destruct (assign s M q w) eqn:Change end; [|discriminate]; injection Put as <-; try exact Fits.
  eapply NativeUnrFrameBlocks.inside; [exact Fits| |exact Change].
  cbn [object] in Valid. intro Eq. rewrite Eq in Valid. contradiction.
Qed.

Local Lemma after_free : forall E f p n h g, numbered h -> backed E f h ->
  freed p n h = Some g -> backed E f g.
Proof.
  intros * Names Before Gone.
  destruct (NativeUnrFrameHistory.released_at _ _ _ _ Gone) as (b & _ & _ & Out).
  exact (NativeUnrFrameBlocks.without _ _ _ _ _ Before Out
    (remove_cell_gone _ _ _ (proj1 Names) Out)).
Qed.

Local Lemma after_pop : forall E f a h g, backed E f h -> popped a h = Some g -> backed E f g.
Proof.
  intros * Before Pop. unfold popped in Pop. destruct (release _ _); [|discriminate].
  injection Pop as <-. exact Before.
Qed.

Local Lemma after_claim : forall bs f E tau m t n k K h e y,
  NativeUnrFramePlacement.reserved bs f (at_host E tau m (BRunning (BClaim t n k) K h))
    e (at_host E tau m (BRunning y K (claimed t n h))) ->
  backed E f h -> backed E f (claimed t n h).
Proof.
  intros * Grant Before.
  destruct (Grant h (claimed t n h) eq_refl eq_refl (Nat.lt_succ_diag_r _))
    as (u & cap & p & (m' & k' & K' & Site & _ & _ & _) & Addr & Fits & _).
  cbn [NativeUnrBufferHost.inside snd] in Site. injection Site as _ <- -> _ _.
  cbn [fst] in Addr,Fits.
  unfold backed. cbn [claimed blocks memory]. rewrite Nat2Z.id.
  replace (VVec t (List.repeat vacant cap)) with (slots t [] cap)
    by (unfold slots; cbn; now rewrite Nat.sub_0_r).
  apply NativeUnrFrameBlocks.fresh; [exact Before|apply Nat.le_0_l|].
  exists p. exact (conj Addr (proj1 (proj1 (array_check_exact _ _ _ _ _) Fits))).
Qed.

Lemma entering : forall E f m, backed E f (p_store m) -> current_store E f (started_at E m).
Proof. intros * Fits. exact (conj (NativeUnrFrameInterior.starting E m) Fits). Qed.

Lemma step : forall bs f E tau m x e y,
  bstep E (kernel_buffer E) x = Some (e,y) ->
  NativeUnrFramePlacement.reserved bs f (at_host E tau m x) e (at_host E tau m y) ->
  NativeUnrPublishedHeap.present (PInside m x) ->
  current_store E f x -> current_store E f y.
Proof.
  intros * One Paid Names [Code Fits].
  split; [exact (NativeUnrFrameInterior.next_command _ _ _ _ One Code)|].
  destruct x as [c K h|ex K h|]; [| |discriminate One].
  - destruct Code as [Cmd Rest].
    destruct c; cbn [bstep NativeUnrBufferMachine.perform] in One.
    all: repeat match type of One with context [match ?r with _ => _ end] => destruct r eqn:? end;
      unfold wrong in One; injection One as <- <-; cbn [ranges];
      first [exact Fits | exact I
        | solve [eapply after_pop; [exact Fits|eassumption]]
        | solve [eapply after_free; [exact Names|exact Fits|eassumption]]
        | solve [eapply after_claim; [exact Paid|exact Fits]]
        | solve [eapply through; [exact (proj1 Cmd)|exact Fits|eassumption]]].
  - cbn [bstep] in One. unfold NativeUnrBufferMachine.unwind in One.
    repeat match type of One with context [match ?r with _ => _ end] => destruct r eqn:? end;
      unfold wrong in One; injection One as <- <-; cbn [ranges];
      first [exact Fits | exact I | eapply after_pop; [exact Fits|eassumption]].
Qed.
