(* The caller can expose several aliases of one cell. Only automatic
   names must be unique. Each EndCell in a physical trace makes its
   name inaccessible for the remainder of this invocation. *)
From Stdlib Require Import List Arith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelProgram NativeKernelSourceDispatch NativeSourceOctets KernelEntry NativeObligations
  NativeUnrTarget NativeUnrScope NativeUnrMachine NativeUnrHost NativeUnrAdaptive
  NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrAnswering NativeUnrBufferMachine
  NativeUnrBufferAgreement NativeUnrBufferClient NativeUnrBufferHost NativeUnrBufferSource
  NativeUnrBufferJoin NativeUnrKernelMembers NativeUnrBufferEndpoint NativeUnrFreshHost
  NativeUnrIntegrated NativeUnrPublishedHeap NativeUnrTableLogic.
From CppL Require NativeUnrBufferBuild NativeUnrBufferEvidence NativeUnrTableStable.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.
Local Abbreviation linked i :=
  (shadow drawing reply event count (stepping i) point event stepP
    (observes i) NativeUnrBufferEndpoint.clock policy smaller reflects).
Local Abbreviation past := NativeUnrTableStable.past.
Local Abbreviation unique := NativeUnrTableStable.unique_automatics.

(* Member automatics use a different arena. Their destruction cannot
   retire a client cell, even when a write goes through a client pointer. *)
Local Lemma member_end : forall E text b a z, bstep E text b <> Some (EndCell a,z).
Proof.
  intros E text [c K h|e K h|o] a z Bad; cbn [bstep] in Bad; [| |discriminate].
  - destruct c; cbn [NativeUnrBufferMachine.perform] in Bad; try discriminate Bad;
      repeat match type of Bad with context [match ?r with _ => _ end] => destruct r eqn:? end;
      try discriminate Bad.
    assert (NotEnd : forall whole l v, written whole l v <> EndCell a).
    { intros bit place data. induction place; cbn [written]; try discriminate; assumption. }
    injection Bad as Same _. exact (NotEnd _ _ _ Same).
  - unfold NativeUnrBufferMachine.unwind in Bad.
    repeat match type of Bad with context [match ?r with _ => _ end] => destruct r eqn:? end;
      discriminate Bad.
Qed.

Lemma client_end : forall i y d a z, observes i y d -> stepP y = Some (EndCell a,z) ->
  inside_call y = None /\ forall q, exists x, stepping i q d = Some (EndCell a,x).
Proof.
  intros i [E [rho p]] [tau x] a z (_ & _ & _ & [_ Seen] & _) Step.
  unfold stepP, advance, ppace in Step. cbn [fst snd] in Step.
  destruct (pstep _ _ _ _ _ _ _ p) as [[op t]|] eqn:One; [|discriminate].
  injection Step as -> _. cbn [snd] in Seen.
  destruct p as [c K own h|e K own h|m b|o]; cbn [pstep] in One; try discriminate One.
  3: {
    destruct b as [c K h|e K h|[h r|h e| |]]; cbn [pleave] in One; try discriminate One.
    3: destruct (j_back _ _ _) as [[[v own] h']|]; discriminate One.
    all: match type of One with context [bstep ?F ?text ?b] =>
      destruct (bstep F text b) as [[e' b']|] eqn:B; [|discriminate One];
      injection One as -> _; exact (False_rect _ (member_end _ _ _ _ _ B))
    end. }
  - destruct c; cbn [pperform] in One; try discriminate One;
      repeat match type of One with context [match ?r with _ => _ end] => destruct r eqn:? end;
      try discriminate One.
    injection One as -> _. inversion Seen; subst x. split; [reflexivity|intros q].
    pose proof (retired_view own a h) as R.
    match goal with Eq : retired _ _ = Some _ |- _ => rewrite Eq in R end.
    unfold stepping, pace. cbn [fst snd step NativeUnrMachine.perform].
    rewrite <- R. eexists. reflexivity.
  - unfold punwind in One.
    repeat match type of One with context [match ?r with _ => _ end] => destruct r eqn:? end;
      try discriminate One.
    injection One as -> _. inversion Seen; subst x. split; [reflexivity|intros q].
    pose proof (retired_view own a h) as R.
    match goal with Eq : retired _ _ = Some _ |- _ => rewrite Eq in R end.
    unfold stepping, pace. cbn [fst snd step NativeUnrMachine.unwind].
    rewrite <- R. eexists. reflexivity.
Qed.

Lemma reflects_end : forall i pi y d es fs z w, linked i pi y d es fs z w ->
  observes i y d -> forall a, In (EndCell a) es -> In (EndCell a) fs.
Proof.
  intros i pi y d es fs z w Trace.
  induction Trace as [y d|y d e u es gs z w Step [Next (E & b & b' & Inside & _)] _ IH
    |y d e u d' fs es gs z w Step NE Course Next _ _ _ IH]; intros At a Occ; [contradiction| |].
  - destruct Occ as [->|Later]; [|exact (IH Next a Later)].
    rewrite (proj1 (client_end _ _ _ _ _ At Step)) in Inside. discriminate.
  - apply in_or_app. destruct Occ as [->|Later]; [left|right; exact (IH Next a Later)].
    destruct Course as [d|d f d1 fs d' First Rest]; [contradiction|].
    destruct (proj2 (client_end _ _ _ _ _ At Step) (pi (count d))) as [t Source].
    unfold on in First. rewrite Source in First. injection First as <- _. now left.
Qed.

(* Reads, writes and new declarations cannot bring an expired name
   back into scope. During a member the suspended caller's stack
   belongs to the store on entry to that member. *)
Definition scoped es K h :=
  unique K (memory (client h)) /\ forall a, In (EndCell a) es -> past a (client h).

Definition ended es (u : stage point) :=
  match u with
  | Within _ (_,(_,PRunning _ K _ h)) | Within _ (_,(_,PUnwound _ K _ h)) =>
      scoped es K h
  | Within _ (_,(_,PInside m _)) => scoped es (p_frames m) (p_store m)
  | _ => True
  end.

Local Lemma through_view : forall es K own h,
  unique K (memory (view kernel_anatomy own h)) ->
  (forall a, In (EndCell a) es -> past a (view kernel_anatomy own h)) -> scoped es K h.
Proof.
  intros es K own h One Gone.
  unfold scoped, unique, once, past in *. rewrite NativeUnrBufferBuild.view_keys in One,Gone.
  exact (conj One Gone).
Qed.

Theorem prefix : forall prior f s es u, let H := integrated prior in
  start H source_octets f s -> NativeUnrTarget.path H s es u -> ended es u.
Proof.
  intros prior f [i tau pi|z] es [|[E [rho p]]] H Start Path; try exact I;
    [|exact (False_rect _ (proj2 Start))].
  destruct (NativeUnrIntegrated.inside prior _ _ _ _ _ _ Start Path)
    as (gs & -> & _ & Ow & Fit & _ & [_ All] & W).
  destruct (All _ _ W) as (fs & [sigma d] & View & _ & Shadow).
  pose proof (shadow_course _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Shadow) as Source.
  pose proof (LedFirst (prepare prior i) tau) as First.
  destruct (NativeUnrBufferEvidence.course_led _ _ _ _ _ Source _ First) as [G Lead].
  pose proof (NativeUnrTableStable.unique_led _ _ _ Ow Lead) as One.
  assert (Gone : forall a, In (EndCell a) (NativeUnrTarget.Action Control :: gs) ->
      NativeUnrTableStable.retired a d).
  { intros a [Bad|Occ]; [discriminate|].
    exact (NativeUnrTableStable.retired_along _ _ _ _ _ Source _ a Ow First
      (or_introl (reflects_end _ _ _ _ _ _ _ _ Shadow (first _ _ Ow Fit) _ Occ))). }
  destruct View as (_ & _ & _ & [_ Seen] & _). cbn [snd] in Seen,One.
  destruct p; [| | |exact I]; inversion Seen; subst d;
    (eapply through_view; [exact One|exact Gone]).
Qed.

Theorem release_end : forall prior f s trace t r fs E picks own h, let H := integrated prior in
  start H source_octets f s -> trace = fs ++ [last_action r] ->
  NativeUnrTarget.path H s fs (Within point (leaving E picks own h r)) -> t = client h ->
  forall a, In (EndCell a) trace -> past a t.
Proof.
  intros prior f s trace t r fs E picks own h H Start -> Last -> a Occ.
  apply in_app_or in Occ as [Occ|[Bad|[]]]; [|discriminate].
  pose proof (prefix _ _ _ _ _ Start Last) as Before.
  destruct r; exact (proj2 Before a Occ).
Qed.
