(* Physical header and array storage for the maximal routed walk.
   Keep the exact prefix preceding the first unplaceable grant. *)
From Stdlib Require Import List Arith ZArith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeCxxRepresentation NativeX86Wide NativeX86Linear NativeWideSubtract
  NativeKernelSourceDispatch NativeSourceOctets KernelEntry NativeObligations
  NativeUnrTarget NativeUnrAdaptive NativeUnrAnswering NativeUnrKernelMembers
  NativeUnrTableRouting.
From CppL Require NativeUnrFrameBudget NativeUnrFrameAddresses NativeUnrFramePlacement
  NativeUnrFrameBank NativeUnrFrameSequence NativeUnrFrameSites NativeUnrFrameImages NativeUnrFrameResources
  NativeUnrTableSorted NativeUnrFrameProvenance.
Import ListNotations.
Local Open Scope list_scope.

Module T := NativeUnrTableSorted.
Module Q := NativeUnrTableRouting.
Module Hdr := NativeUnrFrameSites.
Module M := NativeUnrFramePlacement.
Local Abbreviation walks := (walk Q.point event Q.stepP).

Definition storage names addr bs f x es z :=
  NativeUnrFrameImages.realised bs f x es /\ NativeUnrFrameProvenance.history bs f x es /\
  forall m, data_words m -> exists n, NativeUnrFrameSequence.sequence names addr bs f x es z m n /\ data_words n.

Lemma produce : forall sym i init pi es fs gs y names addr bs f,
  let x := Q.initial i init in
  start T.sorted_table source_octets sym (Calling Q.point i init pi) ->
  NativeUnrFrameSequence.roster x es names -> NativeUnrFrameBank.locations bs names addr ->
  es = fs ++ gs -> walks x fs y ->
  NativeUnrFrameImages.realised bs f x fs -> storage names addr bs f x fs y.
Proof.
  intros sym i init pi es fs gs y names addr bs f x Start [Unique Found] Places Cut Prefix Images.
  split; [exact Images|]. split; [exact (NativeUnrFrameProvenance.account _ _ _ _ _ _ _ Start Images)|].
  refine (NativeUnrFrameSequence.realise _ _ _ _ _ _ _ Unique Places Prefix _ Images).
  intros a (us & vs & w & Eq & Part & Used). apply Found.
  exists us,(vs ++ gs),w. split; [now rewrite Cut, Eq, app_assoc|now split].
Qed.

Definition choice E names b bs f x es z :=
  let addr := Hdr.address b names in
  let installed := storage names addr bs f in
  (installed x es z \/
   exists fs y e w gs,
     es = fs ++ e :: gs /\ walks x fs y /\ Q.stepP y = Some (e,w) /\
     installed x fs y /\ M.exhausted bs f (NativeUnrFrameAddresses.project y) e (NativeUnrFrameAddresses.project w) /\ walks w gs z) /\
  (NativeUnrFrameBudget.room E bs es -> installed x es z).

Local Lemma place : forall sym i init pi es z names b extra f,
  let x := Q.initial i init in
  let E := allocator (environment i) in
  let bs := Hdr.headers b names ++ extra in
  start T.sorted_table source_octets sym (Calling Q.point i init pi) ->
  walks x es z -> NativeUnrFrameSequence.roster x es names -> Hdr.fits b names ->
  NativeUnrFrameImages.placement bs f x es z -> (NativeUnrFrameBudget.room E bs es -> NativeUnrFrameImages.realised bs f x es) ->
  choice E names b bs f x es z.
Proof.
  intros sym i init pi es z names b extra f x E bs Start Run Listed Fits Layout Enough.
  pose proof (produce sym i init pi es) as Build.
  assert (Go : forall fs gs y, es = fs ++ gs -> walks x fs y -> NativeUnrFrameImages.realised bs f x fs ->
    storage names (Hdr.address b names) bs f x fs y).
  { intros fs gs y. exact (Build fs gs y _ _ _ _ Start Listed (Hdr.locations _ _ extra Fits)). }
  pose proof (Go es [] z (eq_sym (app_nil_r es)) Run) as Full.
  split; [|exact (fun Room => Full (Enough Room))].
  destruct Layout as [All|(fs & y & e & w & gs & Cut & Prefix & Step & All & NoneFit & Rest)].
  - left. exact (Full All).
  - right. exists fs,y,e,w,gs. split; [exact Cut|]. split; [exact Prefix|]. split; [exact Step|].
    exact (conj (Go _ _ _ Cut Prefix All) (conj NoneFit Rest)).
Qed.

Definition allocated i init es z :=
  let x := Q.initial i init in
  exists names, NativeUnrFrameSequence.roster x es names /\
    forall b, Hdr.fits b names ->
      disjoint (Hdr.headers b names) /\
      forall extra, let bs := Hdr.headers b names ++ extra in
        disjoint bs -> exists f, choice (allocator (environment i)) names b bs f x es z.

Theorem execution : forall sym i init pi,
  start T.sorted_table source_octets sym (Calling Q.point i init pi) ->
  exists es z, NativeUnrFrameResources.resources sym i init pi es z /\ allocated i init es z.
Proof.
  intros * Start.
  destruct (NativeUnrFrameResources.execution _ _ _ _ Start) as (es & z & Conditions).
  exists es,z. split; [exact Conditions|].
  destruct Conditions as (_ & _ & _ & Run & _ & Available & _).
  destruct (NativeUnrFrameSequence.collect _ _ _ Run) as (names & Listed).
  exists names. split; [exact Listed|]. intros b Fits. split; [exact (Hdr.separate _ _ Fits)|].
  intros extra bs Clear. destruct (Available _ Clear) as (f & Layout & Enough).
  exists f. exact (place _ _ _ _ _ _ _ _ extra _ Start Run Listed Fits Layout Enough).
Qed.
