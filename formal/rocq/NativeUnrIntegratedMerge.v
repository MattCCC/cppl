(* The sorted-range precondition holds before merge consumes either
   input. Querying the comparator never consumes a client request. *)
From Stdlib Require Import List ZArith Arith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeCxxLogic NativeKernelSourceDispatch NativeKernelRequestService NativeSourceOctets KernelEntry NativeObligations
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

(* Retry privately with the same choices, sizes and growth policy.
   Even if every comparison on the original allocator failed, a false
   result or a concrete size limit must now be exhibited for each pair. *)
Definition grant r :=
  Reply (r_spare r) (r_grown r) (r_buffer r) (fun _ _ => false) (r_turn r) (r_natural r).

Definition pair_result F s less p j k picks (failure : list event -> exception_kind -> Prop) :=
  let cmd := L.pair_test less p k j (fun b => Return (RVal (VBool b))) in
  exists fs o, drawn F (NativeUnrHost.entered captured) (NativeUnrHost.opened captured) picks 0
    (Running cmd [] s) fs (Stopped o) /\
    match o with
    | Returned _ r => r = RVal (VBool false)
    | Raised _ ex => failure fs ex
    | _ => False
    end.

Definition compared E s less p n :=
  forall answers j k picks, j <= k -> k < n ->
    let F := replying E (fun m => grant (answers m)) in
    pair_result F s less p j k picks (fun fs ex => caused F fs ex /\
      match ex with
      | StorageFailure (asked,limit) => limit = difference_max /\ (limit < asked)%Z
      | LengthFailure (Some (asked,limit)) | ArrayLengthFailure (Some (asked,limit)) =>
          (limit < asked)%Z /\ limit_of E limit
      | _ => False
      end).

Local Lemma all_pairs : forall E s less p n,
  (forall answers, range_ok captured (replying E answers) s less p n) ->
  compared E s less p n.
Proof.
  intros E s less p n All answers j k picks Le Lt.
  set (F := replying E (fun m => grant (answers m))).
  pose proof (All (fun m => grant (answers m)) j k Le Lt) as Pass.
  inversion Pass as [y d Finite Good _]; subst y d.
  assert (Stops : forall x, Acc (fun y x => exists pick e,
    NativeUnrMachine.step F (NativeUnrHost.entered captured) (NativeUnrHost.opened captured) pick x = Some (e,y)) x ->
    forall t, exists fs o, drawn F (NativeUnrHost.entered captured) (NativeUnrHost.opened captured) picks t x fs (Stopped o)).
  { intros x A. induction A as [x _ IH]. intros t.
    destruct (NativeUnrMachine.progress F (NativeUnrHost.entered captured) (NativeUnrHost.opened captured) (picks t) x)
      as [(o & ->)|(e & y & Next)].
    - exists [],o. constructor.
    - destruct (IH y (ex_intro _ _ (ex_intro _ _ Next)) (S t)) as (fs & o & Run).
      exists (e :: fs),o. econstructor; eassumption. }
  destruct (Stops _ Finite 0) as (fs & o & Run). exists fs,o. split; [exact Run|].
  specialize (Good _ _ (drawn_runs _ _ _ _ _ _ _ _ Run)).
  destruct o as [t r|t ex| |]; try exact Good.
  destruct Good as [Kind Paid]. split; [exact Paid|].
  destruct Paid as (op & part & ds & _ & Fail).
  pose proof (serve_justified _ _ _ _ _ Fail) as Bound.
  destruct ex as [| | | | | |[[]|]|[[]|]|[]]; try discriminate Kind; try exact Bound.
  destruct Bound as (a & b & r & _ & Refused). discriminate Refused.
Qed.

(* Growing beyond the required capacity can itself exceed difference_max.
   At exact capacity, even changing the spare room, operation number or
   allocator cannot satisfy the failing need on this ABI and library. *)
Definition exact_growth r :=
  Reply (r_spare r) (fun n => n) (r_buffer r) (r_refuses r) (r_turn r) (r_natural r).
Definition least E answers := replying E (fun m => grant (exact_growth (answers m))).

Local Open Scope Z_scope.
Local Lemma minimum_failure : forall E answers op i d ex,
  serve (least E answers) op i [d] = Some ex ->
  forall other n j, serve (replying E other) n j [d] <> None.
Proof.
  intros E answers op i d ex Bad other n j Ok.
  set (F := least E answers) in *. set (G := replying E other) in *.
  pose proof (Forall_inv (serve_held _ _ _ _ Ok)) as Fits.
  cbn [serve] in Bad, Ok. destruct (demand_of F op d) as [a l| |r] eqn:Ask; [|discriminate|].
  - assert (Too : too_long F d) by (apply (demand_invalid F op); eauto).
    assert (Same : too_long G d) by (destruct d; exact Too).
    destruct (proj2 (demand_invalid G n d) Same) as (b & m & Eq). rewrite Eq in Ok. discriminate.
  - destruct (Z.ltb_spec difference_max (bytes r)) as [Large|]; [|discriminate Bad].
    apply (Z.lt_irrefl difference_max). eapply Z.lt_le_trans; [exact Large|].
    assert (Min : forall l k, capacity_for F op l k = k).
    { intros. unfold capacity_for. change (Z.max k (Z.min k l) = k). lia. }
    destruct d as [t k|t k|t m k|k|m k|t w c|t|u v|]; cbn [demand_of] in Ask;
      repeat match type of Ask with context [if ?b then _ else _] =>
        destruct b eqn:?; try discriminate end;
      rewrite ?Min in Ask; injection Ask as <-; try exact Fits.
    3-6: first [exact (proj2 Fits) | exact (object_bounded E t) |
                 exact (proj2 (row_positive E u v)) | exact (proj2 (shared_positive E))].
    (* An out-of-line string must also hold its terminator. *)
    all: cbn [demand_of] in Ok; destruct (text_limit G <? Z.of_nat k); [discriminate|].
    2: match goal with H : orb _ _ = false |- _ => apply Bool.orb_false_iff in H as [H _] end.
    all: match goal with H : (?len <=? inline_text _) = false |- _ =>
      change ((len <=? inline_text G) = false) in H; rewrite H in Ok end.
    2: cbn [orb] in Ok; destruct (Z.leb_spec (Z.of_nat k) (text_room G n m)) as [Room|];
      [unfold text_room in Room; cbn [bytes characters]; lia|].
    all: destruct (Z.ltb_spec difference_max (bytes (characters (capacity_for G n (text_limit G) (Z.of_nat k)))))
      as [|Bound]; [discriminate Ok|]; cbn [bytes characters] in Bound |- *; unfold capacity_for in Bound; lia.
Qed.
Local Close Scope Z_scope.

Definition unavoidable E F fs ex :=
  exists op part pre d tail,
    In (RequestAt op part (pre ++ d :: tail)) fs /\ serve F op part pre = None /\
    serve F op (final_ask F op part pre) [d] = Some ex /\
    forall other n j, serve (replying E other) n j [d] <> None.

Definition at_minimum E s less p n :=
  forall answers j k picks, j <= k -> k < n ->
    let F := least E answers in pair_result F s less p j k picks (unavoidable E F).

Theorem minimum_comparisons : forall E s less p n,
  compared E s less p n -> at_minimum E s less p n.
Proof.
  intros E s less p n All answers j k picks Le Lt.
  destruct (All (fun m => exact_growth (answers m)) j k picks Le Lt) as (fs & o & Run & Good).
  exists fs,o. split; [exact Run|]. destruct o as [t r|t ex| |]; try exact Good.
  destruct Good as [(op & part & ds & Event & Failed) _].
  destruct (first_refusal _ _ _ _ _ Failed) as (pre & d & tail & -> & Paid & Bad).
  exists op,part,pre,d,tail. exact (conj Event (conj Paid (conj Bad (minimum_failure E answers _ _ _ _ Bad)))).
Qed.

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
    compared E y less p (length xs) /\ compared E y less q (length ys) /\
    at_minimum E y less p (length xs) /\ at_minimum E y less q (length ys) /\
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
  pose proof (all_pairs _ _ _ _ _ Left) as Xs. pose proof (all_pairs _ _ _ _ _ Right) as Ys.
  split; [exact Xs|]. split; [exact Ys|].
  split; [exact (minimum_comparisons _ _ _ _ _ Xs)|]. split; [exact (minimum_comparisons _ _ _ _ _ Ys)|].
  repeat rewrite <- app_assoc in Run. cbn [app] in Run.
  exact (conj Run (proj2 (execute prior) _ _ _ _ _ _ Begin Run)).
Qed.
End Merge.
