(* The marked calls of the routed client. The event, the store used by
   the member contract, and the reply to its caller share one run. *)
From Stdlib Require Import List ZArith Arith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeKernelSourceDispatch NativeSourceOctets KernelEntry NativeObligations
  NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform
  NativeUnrPlatforms NativeUnrScope NativeUnrAnswering NativeUnrKernelMembers
  NativeUnrBufferMachine NativeUnrBufferSource NativeUnrBufferJoin NativeUnrBufferSimple NativeUnrTableRouting.
From CppL Require NativeUnrFrameHost NativeUnrFrameRoute NativeUnrTableSorted
  NativeUnrBufferBound NativeUnrBufferReturn NativeUnrIntegratedExecution NativeUnrIntegratedAllocation
  NativeUnrFrameCleanup NativeUnrFrameGrowth NativeUnrFrameAppend NativeUnrFrameStable NativeUnrFrameScope.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Module T := NativeUnrTableSorted.
Module Q := NativeUnrTableRouting.
Module F := NativeUnrFrameHost.
Module D := NativeUnrFrameRoute.
Module X := NativeUnrIntegratedExecution.
Module U := NativeUnrIntegratedAllocation.
Module C := NativeUnrFrameCleanup.
Module G := NativeUnrFrameGrowth.
Module L := NativeUnrFrameAppend.
Module S := NativeUnrFrameStable.
Local Abbreviation at_host s es E tau p := (D.reached s es (E,(tau,p))).
Local Abbreviation runs E m := (bruns E (kernel_buffer E) (B.started_at E m)).

Definition resumed s es E tau m : U.member_continuation :=
  fun gs e p =>
    at_host s (C.interval es gs e) E tau p /\
    exists ns o, runs E m gs ns (BStopped o) /\ Forall defined gs /\
      B.stepP (E,(tau,H.PInside m (BStopped o))) = Some (e,(E,(tau,p))) /\
      forall fs ms a, runs E m fs ms (BStopped a) -> gs = fs /\ ns = ms /\ o = a.

Definition effect (go : U.member_continuation) E j args k K own h :=
  match j with
  | 83%positive => U.construction go E args k K own h
  | 88%positive => C.disposal go E args k K own h
  | 95%positive => G.capacity_at go E args k K own h
  | 96%positive | 97%positive => L.append_effect go E j args k K own h
  | _ => S.stable j /\ S.stable_at go E j args k K own h
  end.

Local Lemma contract : forall i d go E tau j args k K own h,
  ready i -> B.observes i (E,(tau,H.PRunning (Invoke j args k) K own h)) d ->
  C.member_site go E tau j args k K own h ->
  join own j args = H.JMember -> effect go E j args k K own h.
Proof.
  intros * Ready View Site J.
  destruct (Pos.eq_dec j 89) as [->|Ne].
  { assert (St : S.stable 89) by (left; reflexivity).
    exact (conj St (S.dispatch_at _ _ _ _ _ _ _ _ _ Site St J)). }
  destruct (classified own j args Ne J) as [Shape|(mk & d' & p & Kind & _)].
  - destruct Shape.
    + refine (U.construct_at _ _ _ _ _ _ _ _ _ _ Ready View _ (fun _ => proj2 (proj2 Site))).
      now rewrite J.
    + exact (C.destroy_at _ _ _ _ _ _ _ _ Site J).
    + assert (St : S.stable 93) by (right; right; left; reflexivity).
      exact (conj St (S.dispatch_at _ _ _ _ _ _ _ _ _ Site St J)).
    + exact (G.reserve_at _ _ _ _ _ _ _ _ Site J).
    + exact (L.push_at _ _ _ _ _ _ _ _ _ Site (or_introl eq_refl) J).
    + exact (L.push_at _ _ _ _ _ _ _ _ _ Site (or_intror eq_refl) J).
  - assert (St : S.stable j) by (destruct Kind; unfold S.stable; auto 6).
    pose proof (S.dispatch_at _ _ _ _ _ _ _ _ _ Site St J) as Done.
    destruct Kind; exact (conj St Done).
Qed.

Definition execution s es E tau j args k K own h :=
  let m := H.Pending j args k K own h in
  (exists i init pi, s = Calling Q.point i init pi /\ E = NativeUnrKernelMembers.allocator (environment i) /\
    NativeUnrBufferReturn.member_reply i m) /\
  (forall fs ns x, runs E m fs ns x ->
    at_host s ((es ++ [Action Control]) ++ fs) E tau (H.inside m x)) /\
  effect (resumed s es E tau m) E j args k K own h.

Theorem calls : forall f s es E tau j args k K own h,
  let p := (E,(tau,H.PRunning (Invoke j args k) K own h)) in
  start T.sorted_table source_octets f s -> D.reached s es p ->
  X.checked_growth (Within B.point p) /\ join own j args <> H.JLacking /\
  (j = 83%positive -> join own j args = H.JMember) /\
  (join own j args = H.JMember -> execution s es E tau j args k K own h).
Proof.
  intros f s es E tau j args k K own h p Start Path.
  destruct (D.observed _ _ _ _ Start Path I) as (i & init & pi & d & First & Ready & View & Safe).
  assert (Ok : join own j args <> H.JLacking).
  { intros Bad. refine (Safe (Fault Control) (E,(tau,H.PStopped Undefined)) _).
    unfold p,B.stepP,B.advance,H.ppace. cbn [fst snd H.parranges H.pstep H.pperform]. now rewrite Bad. }
  split; [exact (U.observed_length _ _ _ _ _ _ _ _ _ _ View)|].
  split; [exact Ok|]. split.
  { intros ->. exact (proj1 (U.birth_site _ _ Ok)). }
  intros J. set (m := H.Pending j args k K own h).
  destruct (D.invocation _ _ _ _ _ _ _ _ _ _ _ Start Path J)
    as (a & init' & pi' & Eq & Env & Reply & Text & gs & ns & u & r & Run & Clear & _).
  split; [exists a,init',pi'; exact (conj Eq (conj Env Reply))|]. split; [exact Text|].
  refine (contract _ _ _ _ _ _ _ _ _ _ _ Ready View _ J).
  split; [do 2 eexists; exact View|]. split.
  - destruct Path as (b & v & Earlier & Same).
    destruct (F.prefix _ _ _ _ _ Start Earlier) as [[_ [Live _]] _].
    rewrite Same in Live. exact Live.
  - intros fs ms w t e z stop Body Back.
    assert (Final : at_host s ((es ++ [Action Control]) ++ fs) E tau (H.PInside m stop)).
    { pose proof (Text _ _ _ Body) as End. unfold stop. destruct t; exact End. }
    split; [exact (D.next _ _ _ _ _ _ Start Final eq_refl Back)|].
    destruct (NativeUnrBufferReturn.same_stop _ _ _ _ _ _ _ _ Body Run) as [-> _].
    eexists. eexists. split; [exact Body|]. split; [exact Clear|]. split; [exact Back|].
    intros xs notes a' Other. exact (NativeUnrBufferReturn.same_stop _ _ _ _ _ _ _ _ Body Other).
Qed.

Module Scope := NativeUnrFrameScope.

Theorem lifetime : forall f s es E tau a r K own h,
  start T.sorted_table source_octets f s ->
  at_host s es E tau (Scope.closing a r K own h) -> own a = true ->
  Scope.finished (fun fs p => at_host s fs E tau p) es E a r K own h.
Proof.
  intros * Start Path Own.
  refine (Scope.finish_at (fun fs p => at_host s fs E tau p) es E tau a r K own h Path Own _ _ _).
  - intros fs p e q Earlier Exit Step.
    refine (D.next _ _ _ _ _ _ Start Earlier _ Step).
    destruct p as [c stack holds st| | |]; try contradiction; [destruct c; try contradiction|]; reflexivity.
  - intros fs p (b & v & Earlier & Same).
    destruct (F.prefix _ _ _ _ _ Start Earlier) as (_ & _ & Allowed & _).
    rewrite Same in Allowed. exact Allowed.
  - intros fs k stack Earlier Joined.
    destruct (D.observed _ _ _ _ Start Earlier I) as (i & _ & _ & d & _ & _ & Seen & _).
    split; [do 2 eexists; exact Seen|].
    destruct (proj2 (proj2 (proj2 (calls _ _ _ _ _ _ _ _ _ _ _ Start Earlier))) Joined)
      as (_ & _ & p & t & g & data & xs & cap & gs & u & Args & Gone & Quiet & Count & Returned & _).
    exists p,t,g,data,xs,cap,gs,u. exact (conj Args (conj Gone (conj Quiet (conj Count Returned)))).
Qed.
