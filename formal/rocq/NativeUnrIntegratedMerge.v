(* The sorted-range precondition holds before merge consumes either
   input. Querying the comparator never consumes a client request. *)
From Stdlib Require Import List ZArith Arith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeCxxLogic NativeKernelSourceDispatch NativeSourceOctets KernelEntry NativeObligations
  NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrAdaptive NativeUnrPlatforms
  NativeUnrAnswering NativeUnrSortedHost NativeUnrSortedAnswering NativeUnrBufferMachine
  NativeUnrBufferHost NativeUnrBufferSource NativeUnrKernelMembers NativeUnrBufferEndpoint
  NativeUnrBufferClosed NativeUnrBufferSorted NativeUnrFreshHost NativeUnrIntegrated
  NativeUnrCallCoverage NativeUnrIntegratedExecution.
From CppL Require NativeUnrRealize NativeUnrLibrary NativeUnrPublishedHeap.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.
Module L := NativeUnrLibrary.
Module B := NativeUnrBufferEndpoint.
Local Abbreviation access := (NativeUnrTarget.Action Access).
Local Abbreviation run E rho K own h c := (Within point (E,(rho,PRunning c K own h))).
Local Abbreviation store own h := (NativeUnrBufferMachine.view kernel_anatomy own h).

Section Merge.
Variable prior : list value.
Variable i : invocation.
Variable sigma : nat -> nat.
Variable pi : nat -> reply.
Local Abbreviation G := (integrated prior).
Local Abbreviation s := (Calling point i sigma pi).
Hypothesis Begin : start G source_octets (symbol i) s.
Variable E : platform.
Variable rho : nat -> nat.
Variable K : list frame.
Variable own : nat -> bool.
Variable h : hstore.
Local Abbreviation here c := (run E rho K own h c).
Local Abbreviation reached es c := (NativeUnrTarget.path G s es (here c)).

Local Lemma inspected : forall es less p n k, reached es (L.inspect_range less p n k) ->
  (forall policy, range_ok captured (replying E policy) (store own h) less p n) /\
  reached (es ++ [access]) (k tt).
Proof.
  intros es less p n k Path. split.
  - pose proof (launch_paths sorted_buffer (NativeUnrIntegrated.enters prior)
      (reserve prior) (fixed prior) _ _ _ Path) as Walk.
    apply (proj1 (same_buffer_paths _ _ (proj1 Begin) _ _)) in Walk.
    destruct (answering_prefix point stepP exitP initial observes B.clock policy smaller reflects fit
      buffer_refined (E,(rho,PRunning (L.inspect_range less p n k) K own h))
      (ex_intro _ _ (ex_intro _ _ (ex_intro _ _ (conj (proj1 Begin) Walk)))))
      as (a & [tau x] & (Here & _ & _ & [Time Seen] & _) & Checks).
    cbn [fst snd] in Time, Seen, Here. subst tau E.
    inversion Seen as [cmd stack holds st Eq| | |]; subst.
    intros replies. exact (proj1 (NativeUnrRealize.checked_range _ _ _ less p n k K _) (Checks replies)).
  - exact (proj2 (client_step prior _ _ _ _ _ access (E,(rho,PRunning (k tt) K own h))
      Begin Path eq_refl)).
Qed.

Local Lemma load_at : forall es p k, reached es (Load p k) ->
  exists v, fetch (memory (store own h)) p = Some v /\ reached (es ++ [access]) (k v).
Proof.
  intros es p k Path.
  destruct (NativeUnrPrimitiveReads.loaded E rho K own h prior i sigma pi es (RLoc p) k Begin Path)
    as (v & Read & Next).
  exists v. split; [|exact Next].
  destruct (proj2 (NativeUnrPublishedHeap.memory_prefix prior _ _ _ _ Begin Path))
    as (_ & Apart & (l & w & Loc & _ & Value & Get) & _).
  specialize (Read (fun x => Return (RVal x))).
  unfold stepP, advance, ppace in Read. cbn [fst snd pstep pperform parranges] in Read.
  rewrite Apart, Loc, Value in Read. destruct w; try discriminate; now injection Read as <-.
Qed.

Local Lemma impossible : forall es, ~ reached es (Stuck Library).
Proof.
  intros es Path. exact (proj1 (client_step prior _ _ _ _ _ (Fault Library)
    (E,(rho,PStopped Undefined)) Begin Path eq_refl)).
Qed.

Definition sorted_inputs := forall es less a b out k, reached es (L.merge less a b out k) ->
  exists p q o t u v xs ys zs,
    a = RLoc p /\ b = RLoc q /\ out = RVal (VPtr (Some o)) /\
    let y := store own h in
    fetch (memory y) p = Some (VVec t xs) /\ fetch (memory y) q = Some (VVec u ys) /\
    fetch (memory y) o = Some (VVec v zs) /\
    (forall replies, let F := replying E replies in
      range_ok captured F y less p (length xs) /\ range_ok captured F y less q (length ys)) /\
    let rest := L.sequel (L.merged (S (length xs + length ys)) less p q 0 0 xs ys)
      (fun r => L.sequel (L.push_all o r) (fun _ => L.done (RVal VUnit))) k in
    let events := es ++ [access; access; access; access; access] in
    reached events rest /\ finished prior (symbol i) i sigma pi events (here rest).

Theorem ranges : sorted_inputs.
Proof.
  intros es less a b out k Path.
  destruct a as [|p|]; try solve [exact (False_rect _ (impossible _ Path))].
  destruct b as [|q|]; try solve [exact (False_rect _ (impossible _ Path))].
  destruct out as [w| |]; try solve [exact (False_rect _ (impossible _ Path))].
  destruct w; try solve [exact (False_rect _ (impossible _ Path))].
  match type of Path with context [VPtr ?loc] => destruct loc as [o|]; [|exact (False_rect _ (impossible _ Path))] end.
  cbn [L.merge L.sequel L.load] in Path.
  destruct (load_at _ _ _ Path) as (x & X & A).
  destruct (load_at _ _ _ A) as (y & Y & B').
  destruct (load_at _ _ _ B') as (z & Z & C).
  destruct x; try solve [exact (False_rect _ (impossible _ C))].
  destruct y; try solve [exact (False_rect _ (impossible _ C))].
  destruct z; try solve [exact (False_rect _ (impossible _ C))].
  cbn [L.sequel] in C.
  destruct (inspected _ _ _ _ _ C) as (Left & D).
  destruct (inspected _ _ _ _ _ D) as (Right & Run).
  exists p,q,o. do 6 eexists. do 3 (split; [reflexivity|]).
  split; [exact X|]. split; [exact Y|]. split; [exact Z|].
  split; [intro answers; exact (conj (Left answers) (Right answers))|].
  repeat rewrite <- app_assoc in Run. cbn [app] in Run.
  exact (conj Run (proj2 (execute prior) _ _ _ _ _ _ Begin Run)).
Qed.
End Merge.
