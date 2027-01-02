(* Choose the header offset once for the call, including unwinding
   and the snapshot of the caller suspended at a member invocation. *)
From Stdlib Require Import List Arith Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeKernelSourceDispatch NativeSourceOctets KernelEntry NativeObligations
  NativeUnrTarget NativeUnrAdaptive NativeUnrAnswering NativeUnrHost NativeUnrScope
  NativeKernelBufferResident NativeUnrBufferMachine NativeUnrBufferContracts
  NativeUnrTablePickedHost NativeUnrTableRouting.
From CppL Require NativeUnrFrameBank NativeUnrFrameMapped NativeUnrFrameRepresentation
  NativeUnrFramePlacement NativeUnrBufferAgreement NativeUnrFrameLimits NativeUnrFrameAddresses NativeUnrFramePool
  NativeUnrFrameRetirement NativeUnrStopped NativeUnrTableSorted.
Import ListNotations.
Local Open Scope nat_scope.

Module T := NativeUnrTableSorted.
Module Q := NativeUnrTableRouting.
Local Abbreviation project := NativeUnrFrameAddresses.project.
Definition resident offset E own h :=
  NativeUnrFramePool.shared offset E own h /\
  forall bs f addr n a, NativeUnrFrameBank.installed bs f E own h addr n a ->
    forall cl, lookup a (memory (client h)) = Some cl -> own a = true ->
    exists t data xs cap rest, let g := generation cl in let p := NativeUnrFrameMapped.pointer f data in
      buffer_at E t a g data xs cap h /\
      (forall i, NativeUnrFrameRepresentation.indexed own h a g t data xs cap i) /\
      Permutation (NativeUnrFramePlacement.regions bs f h)
        (NativeUnrFrameMapped.together f data (addr a) rest) /\
      resident_buffer E t (memory (NativeUnrFramePool.pool offset own h)) (offset+a)
        data xs cap (addr a) p rest n /\
      NativeUnrFrameRepresentation.contents_at E h t data xs cap (addr a) p rest n.

Local Lemma assembled : forall offset E own h,
  next (blocks h) <= offset -> NativeUnrFramePool.shared offset E own h -> resident offset E own h.
Proof.
  intros * Room Together. split; [exact Together|]. intros bs f addr n a Image cl Read Own.
  destruct (Image _ Read Own) as (t & data & xs & cap & rest & At & Index & Places & [_ Bytes] & Slots).
  exists t,data,xs,cap,rest. split; [exact At|]. split; [exact Index|]. split; [exact Places|].
  split; [|exact Slots]. split; [|exact Bytes].
  exact (NativeUnrFramePool.object_at _ _ _ _ _ _ _ _ _ _ Room Own At).
Qed.

Definition boundary (u : stage Q.point) :=
  match u with
  | Calling _ _ _ _ => 0
  | Within _ y =>
    match snd (snd (project y)) with
    | H.PRunning _ _ _ h | H.PUnwound _ _ _ h => next (blocks h)
    | H.PInside m _ => next (blocks (H.p_store m))
    | H.PStopped _ => 0 end
  end.

Definition common offset y :=
  let p := project y in let E := fst p in
  match snd (snd p) with
  | H.PRunning _ _ own h | H.PUnwound _ _ own h => resident offset E own h
  | H.PInside m _ => resident offset E (H.p_held m) (H.p_store m)
  | H.PStopped _ => True end.

Local Lemma install : forall es y offset, NativeUnrFrameRetirement.safe es y ->
  boundary (Within Q.point y) <= offset -> common offset y.
Proof.
  intros es y offset. unfold NativeUnrFrameRetirement.safe,boundary,common.
  destruct (project y) as [E [tau [cmd K own h|ex K own h|m body|o]]]; cbn [snd fst]; [| | |auto].
  all: intros [_ [Kept _]] Bound; apply assembled; [exact Bound|]; rewrite digits_store in Kept;
    match type of Kept with
    | NativeUnrBufferAgreement.kept _ ?held ?g =>
        exact (NativeUnrFramePool.coexist offset E held g Bound Kept)
    end.
Qed.

Definition shared_in s :=
  exists gs x, NativeUnrTarget.path T.sorted_table s gs x /\
  forall es y, NativeUnrTarget.path T.sorted_table s es (Within Q.point y) ->
    boundary (Within Q.point y) <= boundary x /\ common (boundary x) y.

Theorem execution : forall sym s, start T.sorted_table source_octets sym s -> shared_in s.
Proof.
  intros sym s Start.
  destruct (NativeUnrFrameLimits.terminal _ _ Start) as (es & y & Run & Stopped).
  destruct (NativeUnrStopped.On.highest T.sorted_table boundary NativeUnrFrameLimits.once
    _ _ _ Run Stopped) as (gs & x & Trace & Peak).
  exists gs,x. split; [exact Trace|]. intros fs z Path. pose proof (Peak _ _ Path) as Limit.
  split; [exact Limit|].
  destruct (NativeUnrFrameAddresses.prefix _ _ _ _ Start Path)
    as (i & init & pi & rest & -> & -> & Walk & _).
  exact (install _ _ _ (NativeUnrFrameRetirement.history _ _ _ _ _ Start
    rest [] z (eq_sym (app_nil_r rest)) Walk) Limit).
Qed.
