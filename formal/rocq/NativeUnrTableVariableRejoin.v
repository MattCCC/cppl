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
From CppL Require Import NativeUnrTableRegistrationBound NativeUnrTableRegistrationRange NativeUnrTableRegistrationReads NativeUnrTablePathBound NativeUnrTablePathRank NativeUnrTablePathConversion NativeUnrTablePathContinuation NativeUnrTablePathSingleton NativeUnrTableVariableLayout.
Import BodySteps.
From CppL Require NativeKernelLinearVariable.
From CppL Require Import NativeUnrTableBuildPrefixExit NativeUnrTablePathConversion.
From CppL Require Import NativeUnrTablePathSelector NativeUnrTableVariableFailure NativeUnrTableVariableUnwind NativeUnrTableVariableReturn
  NativeUnrBufferStatements NativeUnrBufferControl NativeUnrBufferPrograms
  NativeUnrBufferDecl NativeUnrBufferOperands NativeUnrTableBuildConvertReturn NativeUnrTablePathGuard.
Local Abbreviation plain := (@NativeUnrBufferStack.scoped ClientRegion unobserved).
Local Abbreviation clean := NativeUnrBufferStack.closed.

(* Only the continuation after the selected definition is a client
   region. The enclosing Builder scope contains table operations. *)
Local Ltac next_command :=
  lazymatch goal with |- ?pred ?cmd => let hd := eval hnf in cmd in change (pred hd) end.

Lemma resume_scope : forall nested a ty q n f idx b sf d v,
  let F := Automatic sf :: Automatic b :: Automatic idx :: Automatic f :: short_stack n [] in
  plain (Automatic d :: F) clean (definition_resume nested a ty q Return n f idx b sf d v).
Proof.
  intros nested a ty q n f idx b sf d v F.
  unfold definition_resume, define_after.
  refine (@into_scope ClientRegion unobserved _ _ _ _ _ _).
  intro value.
  refine (@then_scope ClientRegion unobserved _ _ _ _ _ _ _).
  - destruct nested; repeat apply then_scope; try apply done_scope;
      apply plain_object; intro slot.
    all: intros L ret Ret.
    all: next_command.
    all: lazymatch goal with |- ?pred (Load ?p (fun v => _ ?tail)) =>
      refine (@truth_scope ClientRegion unobserved (RLoc p) _ tail _) end.
    all: intro answer.
    all: next_command.
    all: destruct answer; [exact (Ret CNext)|].
    all: unfold run_statement; remember NativeUnrRun.kernel_marks as marks eqn:Marks.
    all: next_command.
    all: assert (Plain : NativeUnrMarks.declared_class marks division_scope "defined" = None)
      by (subst;vm_compute;reflexivity).
    all: assert (Outside : NativeUnrMarks.table_here marks division_scope (EId "defined" []) = false)
      by (subst;vm_compute;reflexivity).
    all: lazymatch goal with |- context [NativeUnrSource.object_class ?m ?sc ?env ?e] =>
      change (NativeUnrSource.object_class m sc env e)
        with (NativeUnrMarks.declared_class m sc "defined")
    end.
    all: rewrite Plain.
    all: next_command.
    all: rewrite Outside.
    all: next_command.
    all: refine (@load_scope ClientRegion unobserved _ _ _ _); intro loaded.
    all: next_command.
    all: destruct loaded; try exact I.
    all: lazymatch goal with |- ?pred (match ?ok with _ => _ end _) => destruct ok; try exact I end.
    all: next_command.
    all: intro stamp.
    all: next_command.
    all: refine (@load_scope ClientRegion unobserved _ _ _ _); intro err.
    all: next_command.
    all: refine (@copy_scope ClientRegion unobserved err _ _ _); intro payload.
    all: refine (@finish_scope ClientRegion unobserved variable_kind (RVal (VUnexpected payload)) _ _ _).
    all: intros []; apply Ret.
  - apply done_scope.
  - intros [].
    all: next_command.
    all: lazymatch goal with |- ?pred (Leave ?cmd) => change (plain F clean cmd) end.
    1: { unfold after_selected,run_statement.
         remember NativeUnrRun.kernel_marks as marks eqn:Marks.
         assert (Plain : NativeUnrMarks.given_here marks division_scope "index" = false)
           by (subst;vm_compute;reflexivity).
         next_command.
         rewrite Plain. subst marks.
         next_command.
         refine (@load_scope ClientRegion unobserved _ _ _ _). intro u.
         refine (@initialize_scope ClientRegion unobserved _ _ _ _ _ _). intro out.
         apply returned_scope. }
    all: exact (returned_scope n f idx b sf (RVal VUnit)).
Qed.

(* The prefix through a recursive value can contain a table copy. The
   run after the copy charges both machines the same requests. *)
Definition variable_end i site start own k K a M n ds limits G budget St prior w s ms index fs coefficient ts terms :=
  exists plan history tau held u result,
    let target := (tau, ends k K u result) in
    let final := response_point (actual i) tau own held k K result 0 in
    following start history final /\ through_call i site (table_reply i plan) history target /\
    client_at i final target /\
    variable_result i ds limits G budget St prior w s ms index fs coefficient ts terms
      a M n history u result.

Theorem finish_definition : forall i sigma own h k K M n a ty p ds limits G budget St prior w s
    poly index fs coefficient ts terms start nested f idx b sf d r,
  let c := borrow_call a ty (factor_slot p) k in
  let site := (sigma,Running c K (State M n)) in let first := at_host i sigma own h c K in
  let cmd := definition_resume nested a ty (factor_slot p) Return n f idx b sf d in
  let F := Automatic d :: Automatic sf :: Automatic b :: Automatic idx :: Automatic f :: division_stack n k K in
  owed i -> fit (environment i) -> client_at i first site ->
  NativeKernelLinear.builder_at M a ds limits G budget St ->
  accounted prior -> progress_at ds limits G prior w s (fst poly) index St ts terms ->
  NativeKernelLinear.polynomial_fits w s poly ->
  nth_error (fst poly) index = Some (fs,coefficient) -> fs <> [] ->
  fetch M ty = Some (type_value w s) -> root ty <> a ->
  fetch M p = Some (NativeKernelLinear.enc_monomial (fs,coefficient)) -> root p <> a ->
  Syntax.int_ty_ok w s = true ->
  returned_to i site start own cmd F a r ->
  variable_end i site start own k K a M n ds limits G budget St prior w s
    (fst poly) index fs coefficient ts terms.
Proof.
  intros * Ow Fit At Built Account Past Poly Position Nonempty Ty Away Mono Far OK
    (base & head & picks & held & H & clock & answer & Before & Prefix & Seen & Level).
  set (L := map Automatic [d;sf;b;idx;f] ++ short_stack n []).
  set (x := ends cmd L (State H clock) answer).
  set (node := under_caller k K (picks,x)).
  set (point := staged i picks own held (snd node)).
  assert (StateEq : ends cmd F (State H clock) answer = snd node) by (destruct answer;reflexivity).
  assert (PointEq : response_point (actual i) picks own held cmd F answer 0 = point)
    by (destruct answer;reflexivity).
  rewrite PointEq in Before,Seen. rewrite StateEq in Prefix,Seen.
  destruct (dropping_locals [d;sf;b;idx;f] n (Caller k :: K)) as (Slot & No & Stack).
  assert (Code : route x).
  { refine (scoped_remainder i k K picks x point Ow Seen _).
    unfold x. destruct answer as [out|e]; [|exact Stack].
    exact (conj Stack (resume_scope nested a ty (factor_slot p) n f idx b sf d out)). }
  assert (Scope : scope_on n (snd node)) by (destruct answer;exact Slot).
  assert (Open : live_client x) by (destruct answer;exact I).
  destruct (variable_suffix i sigma own h k K M n a ty p ds limits G budget St prior w s
    poly index fs coefficient ts terms head base picks x held Ow Fit At Built Account Past Poly Position
    Nonempty Ty Away Mono Far OK Prefix Seen Scope Open Code)
    as (suffix & tau & last & u & reply & Walk & Run & Back & Local & Post).
  exists (combine_turns node base (turn (actual i))),(head ++ suffix),tau,last,u,reply.
  exact (conj (extend_client _ _ _ _ _ Before Walk) (conj Run (conj Back Post))).
Qed.
