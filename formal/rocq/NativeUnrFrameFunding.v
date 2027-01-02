(* At a successful claim the address check on the routed trace and
   the member's note refer to the same type, count and fresh name. *)
From Stdlib Require Import List ZArith Arith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeCxxRepresentation NativeKernelBufferRange NativeKernelSourceDispatch
  NativeUnrTarget NativeUnrMachine NativeUnrAnswering NativeUnrBufferMachine
  NativeUnrBufferSource NativeUnrBufferHost NativeUnrBufferJoin NativeUnrKernelMembers NativeUnrBufferEndpoint.
From CppL Require NativeUnrFrameHistory NativeUnrFramePlacement NativeUnrFrameBlocks
  NativeUnrFrameCleanup NativeUnrBufferBound.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Module R := NativeUnrFrameHistory.
Module M := NativeUnrFramePlacement.
Module P := NativeUnrFrameBlocks.
Local Abbreviation at_host E tau m x := ((E,(tau,NativeUnrBufferHost.inside m x)) : point).

Fixpoint funded bs f E tau m (x : bconfig) (es : list event) : Prop :=
  match es with
  | [] => True
  | e :: fs => forall y, bstep E (kernel_buffer E) x = Some (e,y) ->
      M.reserved bs f (at_host E tau m x) e (at_host E tau m y) /\ funded bs f E tau m y fs
  end.

Definition award E f b ns :=
  exists c q t n, In (Claimed c q [Slots t (object_size E t) (Z.of_nat n)] None) ns /\
    P.extent_at E f b t n.

Local Lemma first : forall bs f E tau m x es ns z,
  bruns E (kernel_buffer E) x es ns z -> funded bs f E tau m x es ->
  forall h u, R.here (at_host E tau m x) = Some h -> R.here (at_host E tau m z) = Some u ->
    next (blocks h) <= next (blocks u) /\
    (next (blocks h) < next (blocks u) -> award E f (next (blocks h)) ns).
Proof.
  intros bs f E tau m x es ns z Run. induction Run as [x|x e y es ns z Step Rest IH];
    intros Paid h u Old End.
  - rewrite Old in End. injection End as <-. split; [lia|intros;lia].
  - destruct (Paid _ Step) as [Allowed Tail].
    assert (One : stepP (at_host E tau m x) = Some (e,at_host E tau m y)).
    { destruct x; [| |discriminate Step]; unfold stepP,NativeUnrBufferEndpoint.advance,ppace;
        cbn [fst snd NativeUnrBufferHost.inside parranges pstep pleave]; now rewrite Step. }
    destruct (R.interval_balance _ _ _ (NativeUnrFrameCleanup.inside_walk E tau m _ _ _ _ Rest) _ End)
      as (g & Mid & _).
    destruct (IH Tail _ _ Mid End) as [Le More].
    pose proof (R.client_step _ _ _ One) as Edge.
    assert (Forward : next (blocks h) <= next (blocks g)).
    { unfold R.footprint in Edge. rewrite Mid,Old in Edge.
      destruct Edge as [[[Eq _] _]|[[Granted _]|[[b Returned] _]]].
      - lia.
      - destruct Granted as (k & t & n & cont & stack & _ & _ & _ & ->).
        change (next (blocks h) <= S (next (blocks h))). lia.
      - destruct Returned as (p & n & k & K & _ & _ & Out).
        destruct (R.released_at _ _ _ _ Out) as (_ & _ & Eq & _). lia. }
    split; [lia|]. intro Growth.
    destruct (Nat.eq_dec (next (blocks h)) (next (blocks g))) as [Eq|Ne].
    + rewrite Eq. destruct (More ltac:(lia)) as (c & q & t & n & InTail & Word).
      exists c,q,t,n. split; [apply in_or_app; now right|exact Word].
    + destruct (Allowed _ _ Old Mid ltac:(lia)) as (t & n & p & (m' & k & K & Site & _ & Yes & _) & Addr & Fits & _).
      exists (operation h),(asked h),t,n. split.
      * apply in_or_app. left. destruct x as [b stack w| |]; [|discriminate Site|discriminate Step].
        injection Site as _ -> -> ->. cbn [noted]. cbn [fst] in Yes. now rewrite Yes; left.
      * exists p. exact (conj Addr (proj1 (proj1 (array_check_exact _ _ _ _ _) Fits))).
Qed.

Lemma issued : forall bs f E tau m gs ns h r,
  bruns E (kernel_buffer E) (started_at E m) gs ns (NativeUnrBufferBound.finish h r) ->
  funded bs f E tau m (started_at E m) gs ->
  next (blocks (p_store m)) < next (blocks h) ->
  award E f (next (blocks (p_store m))) ns.
Proof.
  intros * Run Paid.
  exact (proj2 (first _ _ _ _ _ _ _ _ _ Run Paid (p_store m) h eq_refl
    (ltac:(destruct r; reflexivity)))).
Qed.

Lemma returned : forall bs f E tau m gs ns o e p g,
  bruns E (kernel_buffer E) (started_at E m) gs ns (BStopped o) ->
  funded bs f E tau m (started_at E m) gs ->
  stepP (E,(tau,PInside m (BStopped o))) = Some (e,(E,(tau,p))) ->
  R.store p = Some g -> next (blocks (p_store m)) < next (blocks g) ->
  award E f (next (blocks (p_store m))) ns.
Proof.
  intros * Run Paid Back Final Growth.
  pose proof (R.transition _ _ _ Back) as Edge.
  change (R.effect E (PInside m (BStopped o)) e p) in Edge. unfold R.effect in Edge.
  rewrite Final in Edge.
  destruct (R.store (PInside m (BStopped o))) as [h|] eqn:Here; [|contradiction].
  destruct Edge as [[[Eq _] _]|[(a & t & n & k & K & Bad & _)|(a & b & n & k & K & Bad & _)]];
    try discriminate Bad.
  assert (End : R.here (at_host E tau m (BStopped o)) = Some h) by (destruct o; exact Here).
  apply (proj2 (first _ _ _ _ _ _ _ _ _ Run Paid (p_store m) h eq_refl End)).
  now rewrite <- Eq.
Qed.

Lemma single : forall E f b ns gs c q t n,
  award E f b ns -> flat_map NativeUnrBufferMachine.question gs = flat_map asking ns ->
  flat_map NativeUnrBufferMachine.question gs = [(c,q,[Slots t (object_size E t) (Z.of_nat n)])] ->
  P.extent_at E f b t n.
Proof.
  intros E f b ns gs c q t n (a & d & k & len & Claim & At) Seen Only.
  assert (Member : In (a,d,[Slots k (object_size E k) (Z.of_nat len)]) (flat_map asking ns)).
  { apply in_flat_map. eexists. split; [exact Claim|now left]. }
  rewrite <- Seen,Only in Member. destruct Member as [Same|[]].
  injection Same. intros. subst. replace n with len by lia. exact At.
Qed.
