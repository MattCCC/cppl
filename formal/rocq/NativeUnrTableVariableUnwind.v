From Stdlib Require Import List String Bool ZArith Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxSemantics
  NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelInterface NativeKernelLinearState NativeKernelOrderedTable
  NativeUnrTarget NativeUnrMachine NativeUnrLibrary NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform
  NativeUnrKernelMembers NativeUnrPlatforms NativeUnrBufferMachine NativeUnrTableStored
  NativeUnrTableMachine NativeUnrTableTree NativeUnrTableLogic NativeUnrTableSearch NativeUnrTableAgreement
  NativeUnrTablePickedHost NativeUnrTableCallbacks NativeUnrTableProjection NativeUnrTablePicks
  NativeUnrSpecialSource NativeUnrSpecialCode NativeUnrTableQuestions NativeUnrTableMembers
  NativeUnrTableSites NativeUnrTableCode NativeUnrTableTurns.
From CppL Require Syntax NativeCxxLogic NativeCxxHeapLogic NativeKernelLinear NativeKernelTrees NativeKernelValues NativeKernelLinearMembers
  NativeUnrBufferEndpoint NativeUnrBufferHost NativeUnrBufferEvidence NativeKernelLinearRanges
  NativeUnrBufferJoin NativeUnrBufferSteps NativeUnrBufferSource NativeUnrBufferClient
  NativeCxxOperands NativeUnrMarks NativeUnrRun NativeUnrRunWithin NativeUnrSource
  NativeUnrTableInsert NativeUnrTableStack NativeUnrTableStable NativeKernelLinearValues NativeUnrOpaque
  NativeUnrTableRank NativeUnrTableValues NativeCxxInteger NativeCxxMaps NativeUnrTableBound NativeCxxOrderBridge NativeUnrCalls NativeUnrBufferTags.
From CppL Require Import NativeUnrTableDispatch NativeUnrTableSource
  NativeUnrTablePathStep NativeUnrTableClientPath NativeUnrTableRangeSteps.
From CppL Require Import NativeUnrTableSubtractRange NativeUnrTableSubtractText NativeUnrTableSubtractCopy NativeUnrTableQueries.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

From CppL Require Import NativeUnrTableArguments.
From CppL Require Import NativeUnrTableBirth NativeUnrTableRegistrationInput NativeUnrTableRegistrationHost
  NativeUnrTableRegistrationNext NativeUnrTableRegistrationClient NativeUnrTableRegistrationConstrain
  NativeUnrTablePathRecurse NativeUnrTablePathFind NativeUnrTablePathBorrow NativeUnrTablePathGuard
  NativeUnrTablePathRepeat NativeUnrTablePathProduct NativeUnrTablePathCoverage
  NativeUnrTablePathWrite.
From CppL Require NativeKernelLinearFactors NativeKernelLinearConstraints NativeKernelLinearLevels
  NativeKernelSubtractDiagnostic NativeUnrBufferFuel Normalize NativeUnrTablePathValue NativeKernelCheckRefinement.
Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Abbreviation charged := NativeUnrTableStack.charged.
Local Abbreviation frame_heap a M n := (memory (frame_at a M n true)).
From CppL Require Import NativeUnrTablePathMove.
From CppL Require Import NativeUnrTablePathEmplace NativeUnrTableCompared NativeUnrTablePickedWalk
  NativeUnrTablePickedPolicy NativeUnrTableBuilder NativeUnrTableDepth NativeUnrTableRegistrationFlow.
From CppL Require Linear NativeKernelLinearValueModel NativeKernelLinearSteps NativeUnrBufferStack NativeUnrBufferClosures.
From CppL Require Import NativeUnrTablePathValue NativeUnrTablePathReturn NativeUnrTablePathState.
Local Abbreviation progress_at ds L G prior w s ms :=
  (NativeKernelLinearValueModel.gathered (signature_of ds) (body_of ds) G (S (max_term_depth L))
    prior w s ms).
From CppL Require Import NativeUnrBufferReview.
Local Abbreviation source i pi := (course drawing reply event count (stepping i) pi).
Local Abbreviation route := (@NativeUnrBufferClosures.in_frames unobserved ClientRegion).
Local Abbreviation staged i sigma own h x :=
  ((actual i,(sigma,replay own h x)) : NativeUnrBufferEndpoint.point).
Local Opaque NativeUnrMarks.table_here NativeUnrMarks.declared_class NativeUnrMarks.table_entry
  NativeUnrMarks.given_here NativeUnrMarks.iterator_here NativeCxxInteger.convert.


Local Abbreviation host_walk := (walk NativeUnrBufferEndpoint.point event NativeUnrBufferEndpoint.stepP).
From CppL Require Import NativeUnrTableVariableReturn.
(* An automatic destructor may invoke helpers and run further local
   handlers. Once its cleanup frame is popped the same exception resumes. *)
Fixpoint no_handler (K : list frame) :=
  match K with [] => True | Handler _ :: _ => False | _ :: F => no_handler F end.

Fixpoint restoring e (K : list frame) :=
  match K with
  | [] => False
  | f :: F => restoring e F \/
      match f with Unwinding u => u = e /\ no_handler F | _ => False end
  end.

Definition propagating e x :=
  match x with
  | Running _ K _ => restoring e K
  | Unwound u K _ => restoring e K \/ (u = e /\ no_handler K)
  | Stopped (Raised _ u) => u = e
  | Stopped (Returned _ _) => False
  | Stopped _ => True
  end.

Lemma keeps_exception : forall E enter open pick x ev y e,
  NativeUnrMachine.step E enter open pick x = Some (ev,y) ->
  propagating e x -> propagating e y.
Proof.
  intros E enter open pick [c F s|u F s|o] ev y e H;
    [destruct c; cbn [NativeUnrMachine.step NativeUnrMachine.perform] in H
    |cbn [NativeUnrMachine.step] in H; unfold NativeUnrMachine.unwind in H |discriminate].
  all: repeat match type of H with
       | Some (match ?z with _ => _ end) = _ => destruct z eqn:?
       | Some (_, match ?z with _ => _ end) = _ => destruct z eqn:?
       | Some (if ?z then _ else _) = _ => destruct z eqn:?
       end; unfold NativeUnrMachine.wrong in H; injection H as <- <-; cbn [propagating restoring no_handler]; tauto.
Qed.

Lemma local_exception : forall i pi sigma e F s es tau t r,
  source i pi (sigma,Unwound e F s) es (tau,Stopped (NativeUnrTableStack.returned t r)) ->
  no_handler F -> r = Thrown e.
Proof.
  intros * Run Free.
  assert (Kept : forall d es z, source i pi d es z -> propagating e (snd d) -> propagating e (snd z)).
  { intros d qs z Course. induction Course as [d|[p x] ev y fs z Step Tail IH]; [exact (fun x => x)|].
    unfold stepping in Step. rewrite pace_on in Step. cbn [fst snd] in Step.
    destruct (NativeUnrMachine.step _ _ _ _ x) as [[tag next]|] eqn:One; [|discriminate].
    injection Step as -> <-. intro Ready. apply IH. exact (keeps_exception _ _ _ _ _ _ _ _ One Ready). }
  pose proof (Kept _ _ _ Run (or_intror (conj eq_refl Free))) as Raised.
  destruct r; [contradiction|]. cbn [snd NativeUnrTableStack.returned propagating] in Raised.
  now rewrite Raised.
Qed.
Lemma local_stack : forall n, @NativeUnrBufferStack.stacked ClientRegion unobserved (short_stack n []).
Proof.
  intro n. split; [|exact (conj I I)].
  cbn [NativeUnrBufferStack.saved NativeUnrBufferStack.inspecting_exit exits record_exits unobserved].
  intro e. cbn [NativeUnrBufferStack.scoped]. split; [discriminate|].
  split; [discriminate|]. apply calling_valid.
  - vm_compute. reflexivity.
  - intros. reflexivity.
  - intros F. discriminate.
  - split; [discriminate|intro; exact I].
Qed.

Lemma dropping_locals : forall locals n K,
  let F := map Automatic locals ++ short_stack n [] in
  In (S n) (NativeUnrBufferStack.automatics (F ++ K)) /\
  no_handler F /\ @NativeUnrBufferStack.stacked ClientRegion unobserved F.
Proof.
  induction locals as [|a rest IH]; intros n K.
  - exact (conj (or_introl eq_refl) (conj I (local_stack n))).
  - destruct (IH n K) as (Slot & No & Stack).
    exact (conj (or_intror Slot) (conj No (conj I Stack))).
Qed.

Theorem variable_throw : forall i sigma own h k K M n a ty p ds limits G budget St prior w s
    poly index fs coefficient ts terms history base picks locals e v entry,
  let c := borrow_call a ty (factor_slot p) k in
  let site := (sigma,Running c K (State M n)) in let first := at_host i sigma own h c K in
  let F := map Automatic locals ++ short_stack n [] in
  let x := Unwound e F v in
  let node := under_caller k K (picks,x) in
  let point := staged i picks own entry (snd node) in
  owed i -> fit (environment i) -> client_at i first site ->
  NativeKernelLinear.builder_at M a ds limits G budget St ->
  accounted prior -> progress_at ds limits G prior w s (fst poly) index St ts terms ->
  NativeKernelLinear.polynomial_fits w s poly ->
  nth_error (fst poly) index = Some (fs,coefficient) -> fs <> [] ->
  fetch M ty = Some (type_value w s) -> root ty <> a ->
  fetch M p = Some (NativeKernelLinear.enc_monomial (fs,coefficient)) -> root p <> a ->
  Syntax.int_ty_ok w s = true ->
  followed first history point -> through_call i site (table_reply i base) history node ->
  client_at i point node ->
  exists policy es tau held u,
    let target := (tau, ends k K u (Thrown e)) in
    let final := response_point (actual i) tau own held k K (Thrown e) 0 in
    followed first es final /\ through_call i site (table_reply i policy) es target /\
    client_at i final target /\
    variable_result i ds limits G budget St prior w s (fst poly) index fs coefficient ts terms
      a M n es u (Thrown e).
Proof.
  intros * Ow Well At Builder Before Past Fit Position Nonempty Ty Away Mono Far OK
    Reached Prefix Seen.
  destruct (dropping_locals locals n (Caller k :: K)) as (Slot & No & Stack).
  destruct (variable_finish i sigma own h k K M n a ty p ds limits G budget St prior w s
    poly index fs coefficient ts terms history base picks x entry Ow Well At Builder Before Past
    Fit Position Nonempty Ty Away Mono Far OK Reached Prefix Seen Slot I
    (scoped_remainder i k K picks x point Ow Seen Stack))
    as (suffix & tau & held & u & r & _ & Actual & Run & Back & Local & Post).
  pose proof (local_exception _ _ _ _ _ _ _ _ _ _ Local No) as ->.
  exists (combine_turns node base (turn (actual i))),(history ++ suffix),tau,held,u. exact (conj Actual (conj Run (conj Back Post))).
Qed.
