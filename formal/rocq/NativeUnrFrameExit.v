(* The all-client exit forgets the member heap. Recover its actual
   preceding step on the routed trace before observing the result. *)
From Stdlib Require Import List Arith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelSourceDispatch NativeSourceOctets KernelEntry NativeObligations
  NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform
  NativeUnrPlatforms NativeUnrScope NativeUnrAnswering NativeUnrKernelMembers
  NativeUnrBufferMachine NativeUnrTableNames NativeUnrTableLoan NativeUnrTableRouting.
From CppL Require NativeUnrFrameAddresses NativeUnrFrameHost NativeUnrFrameRoute
  NativeUnrFrameHistory NativeUnrPublishedHeap NativeUnrTableSorted NativeUnrTableLogic.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Module T := NativeUnrTableSorted.
Module Q := NativeUnrTableRouting.
Module F := NativeUnrFrameHost.
Module D := NativeUnrFrameRoute.
Module Addr := NativeUnrFrameAddresses.
Module R := NativeUnrFrameHistory.
Module L := NativeUnrPublishedHeap.
Module Result := NativeUnrTableLogic.
Local Abbreviation walks := (walk Q.point event Q.stepP).
Local Abbreviation raw p := (snd (snd (p : B.point))).
Local Abbreviation path s es x := (NativeUnrTarget.path T.sorted_table s es (Within Q.point x)).

Local Lemma split_last : forall x es z, walks x es z -> es = [] /\ x = z \/
  exists fs y e, es = fs ++ [e] /\ walks x fs y /\ Q.stepP y = Some (e,z).
Proof.
  intros * Run. induction Run as [x|x a y gs z Step Tail IH]; [left; now split|right].
  destruct IH as [[-> ->]|(fs & w & e & -> & Prefix & End)].
  - exists [],x,a. split; [reflexivity|]. split; [constructor|exact Step].
  - exists (a :: fs),w,e. split; [reflexivity|]. split; [econstructor; eassumption|exact End].
Qed.

Local Lemma exited : forall x o, F.linked (snd x) -> Q.exitP x = Some o ->
  B.exitP (Addr.project x) = Some o.
Proof.
  intros [r [y n]] o Link Exit. unfold F.linked in Link.
  change (A.exitP y = Some o) in Exit. unfold A.exitP in Exit.
  cbn [snd fst] in Link. destruct (snd (A.active y)); try discriminate Exit.
  change (B.exitP (A.client_point y) = Some o). now rewrite Link.
Qed.

Local Lemma last : forall x e z t r, F.coherent (snd x) -> Q.stepP x = Some (e,z) ->
  B.exitP (Addr.project z) = Some (L.observed t r) ->
  exists E tau own h, Addr.project x = L.leaving E tau own h r /\ numbered h /\
    t = NativeUnrBufferMachine.view NativeUnrBufferSource.kernel_anatomy own h /\
    e = L.last_action r.
Proof.
  intros [a v] e [b w] t r [Link [Names _]] One End.
  change (B.exitP (A.client_point (fst w)) = Some (L.observed t r)) in End.
  destruct (proj2 (F.routed _ _ _ _ _ One Link)) as [[_ Client]|[At [Same|Back]]].
  - pose proof (proj1 (L.numbered_step _ _ _ Client Names)) as Reply.
    destruct (A.client_point (fst v)) as [E [tau p]] eqn:Caller.
    unfold B.exitP in End.
    destruct (raw (A.client_point (fst w))) as [| | |o] eqn:Stop; try discriminate End.
    injection End as ->. cbn [fst snd] in Reply.
    change (A.client_point (fst v)) with (Addr.project (a,v)) in Caller.
    destruct r; destruct Reply as (own & h & Before & Good & Eq & Event);
      exists E,tau,own,h; rewrite Caller; subst p; exact (conj eq_refl (conj Good (conj Eq Event))).
  - rewrite Same in At. unfold B.exitP in End.
    destruct (A.client_point (fst w)) as [E [tau [| | |]]]; discriminate.
  - destruct Back as (_ & _ & _ & _ & _ & g & Here & _).
    unfold B.exitP in End. unfold R.here in Here.
    destruct (raw (A.client_point (fst w))); discriminate.
Qed.

Definition boundary s es z t r :=
  exists fs x E tau own h, es = fs ++ [L.last_action r] /\
    path s fs x /\ Q.stepP x = Some (L.last_action r,z) /\
    Addr.project x = L.leaving E tau own h r /\ numbered h /\
    t = client h /\ NativeCxxLogic.below (next t) (memory t) /\
    forall a cl, In (a,cl) (memory t) -> own a = false.

Theorem returned : forall sym s es z t r, start T.sorted_table source_octets sym s ->
  path s es z -> observe_exit T.sorted_table (Within Q.point z) = Some (L.observed t r) ->
  boundary s es z t r.
Proof.
  intros * Start Path Exit.
  destruct (Addr.prefix _ _ _ _ Start Path) as (i & init & pi & gs & -> & -> & Walk & _).
  pose proof (exited z _ (proj1 (F.coherent_run _ _ _ _ Walk)) Exit) as End.
  destruct (split_last _ _ _ Walk) as [[_ <-]|(fs & [a v] & e & -> & Prefix & Final)].
  { discriminate End. }
  destruct (last _ _ _ _ _ (F.coherent_run _ _ _ _ Prefix) Final End)
    as (E & tau & own & h & Caller & Names & State & ->).
  assert (Previous : path (Calling Q.point i init pi) (Action Control :: fs) (a,v)).
  { apply (proj2 (T.same_table_paths _ _ Start _ _)).
    exact (call_path Q.point Q.stepP Q.exitP Q.initial Q.observes Q.clock Q.policy
      Q.below Q.reflects fit _ _ _ _ _ Prefix). }
  assert (Live : D.reached (Calling Q.point i init pi) (Action Control :: fs)
    (L.leaving E tau own h r)).
  { exists a,v. exact (conj Previous Caller). }
  destruct (D.observed _ _ _ _ Start Live ltac:(destruct r; exact I))
    as (j & _ & _ & d & _ & _ & Seen & _).
  destruct (L.visible_client _ _ _ _ _ _ _ Seen) as (Eq & Low & NoneOwned).
  exists (Action Control :: fs),(a,v),E,tau,own,h.
  split; [reflexivity|]. split; [exact Previous|]. split; [exact Final|]. split; [exact Caller|].
  rewrite State,Eq. exact (conj Names (conj eq_refl (conj Low NoneOwned))).
Qed.
