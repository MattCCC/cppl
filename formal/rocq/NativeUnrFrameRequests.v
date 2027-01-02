(* Frame allocations in the actual table host. A retired name stays
   retired through later table work as well as ordinary client steps. *)
From Stdlib Require Import List ZArith Arith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeKernelSourceDispatch NativeSourceOctets KernelEntry NativeObligations
  NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform
  NativeUnrKernelMembers NativeUnrPlatforms NativeUnrScope NativeUnrAnswering
  NativeUnrBufferMachine NativeUnrTableNames NativeUnrTableRouting.
From CppL Require NativeUnrFrameHost NativeUnrFrameRoute NativeUnrTableSorted
  NativeUnrFrameHistory NativeUnrIntegratedExecution NativeUnrPublishedHeap
  NativeUnrTableStable NativeUnrMemberStorage NativeUnrBufferAgreement NativeCxxHeap.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Module T := NativeUnrTableSorted.
Module Q := NativeUnrTableRouting.
Module F := NativeUnrFrameHost.
Module D := NativeUnrFrameRoute.
Module X := NativeUnrIntegratedExecution.
Module L := NativeUnrPublishedHeap.
Module R := NativeUnrFrameHistory.
Local Abbreviation suspended v := (A.client_point (fst (v : P.point))).
Local Abbreviation raw v := (snd (snd (suspended v))).
Local Abbreviation walks := (walk Q.point event Q.stepP).
Local Abbreviation stage_at r v := (Within Q.point (r,v)).
Local Abbreviation at_host s es E tau m x := (D.reached s es (E,(tau,H.PInside m x))).

Lemma preserved : forall x es y, walks x es y -> F.coherent (snd x) ->
  F.coherent (snd y) /\ L.continues (raw (snd x)) (raw (snd y)).
Proof.
  intros x es y Run. induction Run as [x|[r v] e [t w] fs z Step Tail IH].
  - exact (fun C => conj C (fun _ H => H)).
  - intros [Link Old]. destruct (F.routed _ _ _ _ _ Step Link) as [Next One].
    destruct (F.next_store _ _ _ One Old) as [New Head].
    destruct (IH (conj Next New)) as [Good Rest].
    exact (conj Good (fun base Past => Rest base (Head base Past))).
Qed.

Definition remains b r v :=
  forall fs t w h, walks (r,v) fs (t,w) -> R.here (suspended w) = Some h ->
    NativeUnrTableStable.past b (blocks h).

Local Lemma retired : forall g b r v,
  R.here (suspended v) = Some g -> F.coherent v ->
  b < next (blocks g) -> lookup b (memory (blocks g)) = None -> remains b r v.
Proof.
  intros g b r v At Good Prior Empty fs t w h Run End.
  assert (Expired : NativeUnrTableStable.past b (blocks g)).
  { split; [exact Prior|]. intros Live. destruct (named_in _ _ Live). congruence. }
  assert (From : L.storage_trace g (raw v)).
  { unfold R.here in At. destruct (raw v) as [| |m [| |[| | |]]|];
      cbn [R.store] in At; try discriminate; injection At as <-;
      exact (conj (L.ScopeHistory.Idle _) (fun _ Old => Old)). }
  pose proof (proj2 (preserved _ _ _ Run Good) g From) as After.
  change (L.storage_trace g (raw w)) in After. unfold R.here in End.
  destruct (raw w) as [| |m [| |[| | |]]|]; cbn [R.store] in End;
    try discriminate; injection End as <-; exact (proj2 After _ Expired).
Qed.

Definition disposed s es E tau m k K g b :=
  exists r v, NativeUnrTarget.path T.sorted_table s (es ++ [Action Release]) (stage_at r v) /\
    suspended v = (E,(tau,H.PInside m (BRunning k K g))) /\ remains b r v.

Definition storage s es env tau m cmd K h :=
  let E := allocator env in
  let follow e x := at_host s (es ++ [e]) E tau m x in
  match cmd with
  | BAcquire ds k =>
      let n := next (client h) in
      X.paid env n 0 ds /\
      follow (RequestAt n 0 ds)
        (match serve E n 0 ds with None => BRunning k K (ticked h)
         | Some ex => BUnwound ex K (ticked h) end)
  | BClaim t n k =>
      let ds := [Slots t (object_size E t) n] in
      let op := operation h in let part := asked h in
      let take := follow (RequestAt op part ds) in
      X.paid env op part ds /\
      match serve E op part ds with
      | Some ex => take (BUnwound ex K (refused h))
      | None => X.acquired env t n h /\
          take (BRunning (k (VPtr (Some (NativeCxxHeap.slot (next (blocks h)) 0)))) K (claimed t n h))
      end
  | BFree p n k =>
      exists g b, freed p n h = Some g /\ X.released p n h g /\
        p = VPtr (Some (NativeCxxHeap.slot b 0)) /\ disposed s es E tau m k K g b
  | _ => True
  end.

Theorem allocation : forall f s es E tau m cmd K h,
  start T.sorted_table source_octets f s -> at_host s es E tau m (BRunning cmd K h) ->
  exists i init pi, s = Calling Q.point i init pi /\ E = allocator (environment i) /\
    storage s es (environment i) tau m cmd K h.
Proof.
  intros f s es E tau m cmd K h Start Path.
  destruct (D.observed _ _ _ _ Start Path I) as (i & init & pi & d & First & _ & View & Safe).
  pose proof (proj1 View) as Eq. cbn [fst] in Eq. subst E.
  exists i,init,pi. split; [exact First|]. split; [reflexivity|].
  pose proof (fun e q => D.next _ _ _ _ e q Start Path eq_refl) as Move.
  assert (Names : numbered h).
  { destruct Path as (r & v & Run & Eq).
    destruct (F.prefix _ _ _ _ _ Start Run) as [[_ [Live _]] _].
    rewrite Eq in Live. exact Live. }
  destruct cmd; try exact I;
    unfold B.stepP,B.advance,H.ppace in Move,Safe;
    cbn [fst snd H.pstep H.pleave bstep NativeUnrBufferMachine.perform H.parranges] in Move,Safe;
    cbn [storage].
  - split; [apply X.paid_here|].
    match goal with |- context [serve ?A ?op ?j ?ds] =>
      destruct (serve A op j ds) as [e|] eqn:Reply end.
    + exact (Move _ _ eq_refl).
    + exact (conj (X.fresh_block _ _ _ _ Names Reply) (Move _ _ eq_refl)).
  - match type of Move with context [freed ?ptr ?n ?h] =>
      destruct (freed ptr n h) as [g|] eqn:Free end.
    2: exact (False_rect _ (Safe _ _ eq_refl)).
    pose proof (X.free_block _ _ _ _ Names Free) as Released.
    pose proof Released as (b & t & gen & xs & Ptr & Get & _ & _ & _ & _ & Clock & _ & Empty & _).
    exists g,b. split; [reflexivity|]. split; [exact Released|]. split; [exact Ptr|].
    destruct (Move _ _ eq_refl) as (r & v & Run & Eq).
    exists r,v. split; [exact Run|]. split; [exact Eq|].
    refine (retired g _ _ _ _ (proj1 (F.prefix _ _ _ _ _ Start Run)) _ Empty).
    + now rewrite Eq.
    + rewrite Clock. exact (proj2 Names _ _ Get).
  - split; [apply X.paid_here|].
    match goal with |- context [serve ?A ?op ?j ?ds] =>
      destruct (serve A op j ds); exact (Move _ _ eq_refl) end.
Qed.
