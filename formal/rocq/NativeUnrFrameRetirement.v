(* The comparator may run while the caller is suspended. Only the
   client's own EndCell events revoke names in its store. *)
From Stdlib Require Import List Arith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelProgram NativeKernelSourceDispatch NativeSourceOctets KernelEntry NativeObligations
  NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform
  NativeUnrKernelMembers NativeUnrPlatforms NativeUnrScope NativeUnrAnswering
  NativeUnrBufferMachine NativeUnrBufferJoin NativeUnrTableMachine NativeUnrTableNames
  NativeUnrTablePickedHost NativeUnrTablePicks NativeUnrTableProjection NativeUnrTableLoan
  NativeUnrTableRouting.
From CppL Require NativeUnrRetirement NativeUnrBufferEvidence NativeUnrTableStable
  NativeUnrTableSorted NativeUnrFrameHost NativeUnrFrameAddresses.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Module T := NativeUnrTableSorted.
Module Q := NativeUnrTableRouting.
Module S := NativeUnrTableStable.
Module Ret := NativeUnrRetirement.
Local Abbreviation project := NativeUnrFrameAddresses.project.
Local Abbreviation walks := (walk Q.point event Q.stepP).
Local Abbreviation aligned i := (shadow drawing reply event count (stepping i)
  Q.point event Q.stepP (Q.observes i) Q.clock Q.policy Q.below Q.reflects).
Local Abbreviation linked y := (NativeUnrFrameHost.linked (snd (y : Q.point))).

Fixpoint events (y : Q.point) (es : list event) :=
  match es with
  | [] => []
  | e :: tail =>
    match Q.stepP y with
    | None => []
    | Some (_,z) =>
        let rest := events z tail in
        if at_table (project y) then rest else e :: rest
    end
  end.

Local Lemma retired_here : forall i y d a z, Q.observes i y d -> linked y ->
  at_table (project y) = false -> Q.stepP y = Some (EndCell a,z) ->
  ~ Q.below z y /\ forall ans, exists x, stepping i ans d = Some (EndCell a,x).
Proof.
  intros i [r [[ [b seg] p rs u] n]] d a [t w] At Link Off Step.
  change (at_table p = false) in Off.
  destruct seg as [s q|E m ctx st|s q]; [contradiction|destruct Link as [On _]; change (at_table p = true) in On; congruence|].
  change (p = q) in Link. subst q.
  destruct (Q.picked _ _ _ _ _ Step) as (v & Pick & Move).
  unfold Q.select in Pick. destruct n as [|n].
  - cbn [Q.calling A.active snd] in Pick. rewrite Off in Pick. injection Pick as <-.
    pose proof (Q.loan_transition _ _ _ Move) as Loan.
    destruct (Q.A.active (fst w)) as [flag segment] eqn:Dest.
    destruct (A.outside_move _ _ _ _ _ _ Off Loan) as (site & last & Eq & End).
    destruct (Ret.client_end _ _ _ _ _ (T.observed_client _ _ _ _ At) End) as [NoneHere Pace].
    split; [|exact Pace]. intros [_ Small].
    change (A.below (fst w) (A.Point (b,AtClient s p) p rs u)) in Small.
    unfold A.below in Small. rewrite Dest,Eq in Small.
    change (B.smaller last p) in Small.
    destruct Small as (F & x & x' & Inner & _).
    change (B.inside_call p = None) in NoneHere. rewrite NoneHere in Inner. discriminate.
  - injection Pick as <-.
    destruct (P.pending_tick i p n d (proj2 (proj1 At))) as (q & TickNow & _).
    destruct (non_table_step_exact _ _ _ TickNow) as [_ Act].
    pose proof (Q.loan_transition _ _ _ Move) as Loan.
    destruct (Q.A.active (fst w)) as [flag segment] eqn:Dest.
    destruct (A.outside_move _ _ _ _ _ _ Off Loan) as (site & last & Eq & End).
    congruence.
Qed.

Local Lemma reflects : forall i pi y d es fs z w, aligned i pi y d es fs z w ->
  Q.observes i y d -> linked y -> forall a, In (EndCell a) (events y es) -> In (EndCell a) fs.
Proof.
  intros * Run. induction Run as [y d|y d e v es gs z w Step [Next Less] Tail IH
    |y d e v d' fs es gs z w Step Ne Course Next Show Said Tail IH]; intros At Link a Occ;
      [contradiction| |].
  all: cbn [events] in Occ; rewrite Step in Occ;
    assert (Later : linked v) by
      (destruct y as [r p], v as [t q]; exact (proj1 (NativeUnrFrameHost.routed _ _ _ _ _ Step Link)));
    specialize (IH Next Later a).
  - destruct (at_table (project y)) eqn:Off; [auto|].
    destruct Occ as [->|After]; [|auto].
    exact (False_rect _ (proj1 (retired_here _ _ _ _ _ At Link Off Step) Less)).
  - apply in_or_app. destruct (at_table (project y)) eqn:Off; [auto|].
    destruct Occ as [->|After]; [left|auto].
    destruct Course as [d|d f d1 fs d' First Rest]; [contradiction|].
    destruct (proj2 (retired_here _ _ _ _ _ At Link Off Step) (pi (count d))) as [x Source].
    unfold on in First. rewrite Source in First. injection First as <- _. now left.
Qed.

Definition covered E K own h es n :=
  let g := Nat.iter n ticked h in Ret.scoped es K g /\ H.tidy E own g.

Definition safe es (y : Q.point) :=
  let n := snd (snd y) in
  match snd (snd (project y)) with
  | H.PRunning _ K own h | H.PUnwound _ K own h => covered (fst (project y)) K own h es n
  | H.PInside m _ => covered (fst (project y)) (H.p_frames m) (H.p_held m) (H.p_store m) es n
  | H.PStopped _ => True
  end.

Local Lemma through : forall i p d es, B.observes i p d -> S.unique_stack (snd d) ->
  (forall a, In (EndCell a) es -> S.retired a (snd d)) ->
  match snd (snd p) with
  | H.PRunning _ K own h | H.PUnwound _ K own h => covered (fst p) K own h es 0
  | H.PInside m _ => covered (fst p) (H.p_frames m) (H.p_held m) (H.p_store m) es 0
  | H.PStopped _ => True
  end.
Proof.
  intros i [E [tau p]] [sigma d] es (Eq & _ & _ & [_ Seen] & _) One Gone.
  cbn [fst] in Eq. subst E.
  cbn [snd] in Seen,One,Gone |- *.
  destruct p; [| | |exact I]; inversion Seen; subst d;
    (split; [eapply Ret.through_view; [exact One|exact Gone]|assumption]).
Qed.

Local Lemma projected : forall i y d es, Q.observes i y d -> S.unique_stack (snd d) ->
  (forall a, In (EndCell a) es -> S.retired a (snd d)) -> safe es y.
Proof.
  intros i [r [y [|m]]] d es At One Gone.
  - exact (through _ _ _ _ (T.observed_client _ _ _ _ At) One Gone).
  - destruct At as [At _]. cbn [snd P.observes] in At.
    destruct (snd (A.active y)); try contradiction.
    destruct At as [Eq (E & tau & own & h & cmd & K & bits & -> & Pending)].
    unfold safe,NativeUnrFrameAddresses.project. cbn [snd fst]. rewrite Eq.
    exact (through _ _ _ _ Pending One Gone).
Qed.

Local Lemma along : forall i init pi es z, owed i -> fit (environment i) ->
  matching Q.point Q.stepP Q.initial Q.observes Q.clock Q.policy Q.below Q.reflects i init pi ->
  walks (Q.initial i init) es z -> safe (events (Q.initial i init) es) z.
Proof.
  intros * Ow Fit [_ All] Walk.
  destruct (All _ _ Walk) as (gs & d & View & _ & Shadow).
  pose proof (shadow_course _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Shadow) as Source.
  pose proof (LedFirst i init) as First.
  destruct (NativeUnrBufferEvidence.course_led _ _ _ _ _ Source _ First) as [G Lead].
  apply (projected _ _ _ _ View (S.unique_led _ _ _ Ow Lead)).
  intros a Occ. apply (S.retired_along _ _ _ _ _ Source _ a Ow First). left.
  refine (reflects _ _ _ _ _ _ _ _ Shadow _ eq_refl a Occ).
  split; [apply P.first; assumption|intros Bad; discriminate].
Qed.

Definition lifetime i init es :=
  forall fs gs y, es = fs ++ gs -> walks (Q.initial i init) fs y ->
    safe (events (Q.initial i init) fs) y.

Lemma history : forall sym i init pi es,
  start T.sorted_table source_octets sym (Calling Q.point i init pi) ->
  lifetime i init es.
Proof.
  intros sym i init pi es (checker & j & sigma & choices & Load & Found & Ow & Fit & Made & Match & Eq)
    fs gs y Cut Prefix.
  injection Eq as <- <- <-. exact (along _ _ _ _ _ Ow Fit Match Prefix).
Qed.
