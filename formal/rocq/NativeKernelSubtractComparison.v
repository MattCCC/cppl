(* On a successful captured result, both post-copy traversals must
   produce its exact coefficients or stop at the same failed request. *)
From Stdlib Require Import List ZArith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxLogic NativeCxxHeap NativeCxxRepresentation
  NativeKernelObjects NativeKernelEncoding NativeKernelInterface NativeKernelLinearState
  NativeKernelLinear NativeKernelOrderedTable NativeKernelSubscriptOperands
  NativeKernelSubtractSchedule NativeKernelSubtractTraversal NativeKernelSubtractLoop
  NativeKernelSubtractExits NativeKernelSubtractDiagnostic NativeKernelSubtractReporting
  NativeKernelSubtractOutcome NativeKernelNodeSearch NativeKernelAutomaticSubtract
  NativeKernelSubtractDecision.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition rejected_request E reserve steps e :=
  only_allocation e /\ exists front A m j,
    steps = front ++ [Trial A (Some (m,j))] /\ serves_node A j = Some e /\
    explains_refusal E reserve (Trial A (Some (m,j))) j.

Lemma fitting_walk : forall E reserve a c b d h u R D steps pre view how x y src dst,
  increasing R -> increasing D -> difference_fits R D x y ->
  managed E (automatic E reserve) a c b d h u 0 src dst steps ->
  walk_result E a c b d h u R D steps pre view how ->
  (how = Continue /\ length steps = length D /\ after_constant x y how = Continue) \/
  (exists e, how = Failed e /\ rejected_request E reserve steps e).
Proof.
  intros E reserve a c b d h u R D steps pre view how x y src dst I J Good Plan Walk.
  pose proof (proj2 (difference_decision _ _ _ _ _ _ _ _ _ _ _ _ _ x y I J Walk)) as Ok.
  destruct how as [| |e].
  - left. split; [reflexivity|]. split; [exact (proj1 Walk)|apply Ok; split; [exact Good|discriminate]].
  - assert (No : forall err, Overflow <> Failed err) by (intros err Impossible; discriminate Impossible).
    specialize (Ok (conj Good No)). discriminate Ok.
  - right. exists e. split; [reflexivity|]. split.
    + destruct Walk as (prefix & v & z & tail & _ & _ & Alloc & _). exact Alloc.
    + exact (last_refusal _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Plan Walk).
Qed.

Definition matching_runs E reserve sc env a c b d h u M n V m R D x y payload :=
  exists steps F s w,
    (forall i step, nth_error steps i = Some step -> charge E reserve a c b d h u i step) /\
    Forall (routed F) steps /\
    let source := reported E E sc env in
    let checker := reported E F sc env in
    let left := source x y (release_terms a) (source_loop E a b steps) in
    let right := checker x y (free_cell c) (checker_loop E F c d h) in
    (length steps = length D /\
     ends left (State M n) (Returned s None) /\
     ends right (State V m) (Returned w None) /\
     exists f g t, term_pair E f a c b d g h t u s w /\
       payload = enc_expression (subtract_rows D R) (x-y) /\
       rows t = enc_terms (subtract_rows D R)) \/
    (exists e, rejected_request E reserve steps e /\
      ends left (State M n) (Raised s e) /\ ends right (State V m) (Raised w e)).

#[local] Opaque source_loop checker_loop reported release_terms free_cell exit_policy term_pair
  enc_expression subtract_rows charge explains_refusal.

Theorem managed_comparison : forall E reserve sc env a c b d h u M n V m R D x y payload,
  increasing R -> increasing D -> difference_fits R D x y ->
  payload = enc_expression (subtract_rows D R) (x-y) ->
  managed_pair E (automatic E reserve) sc env a c b d h u M n V m R D x y ->
  matching_runs E reserve sc env a c b d h u M n V m R D x y payload.
Proof.
  intros E reserve sc env a c b d h u M n V m R D x y payload I J Good Value Run.
  destruct Run as (steps & pre & view & how & s & w & _ & _ & Routes & _ &
    (k & _ & Plan) & Walk & _ & _ & _ & Source & Checker & Exits & _).
  exists steps,(exit_policy E steps (after_clock how (next view)) (after_clock how (next pre)) x y how),s,w.
  split; [exact (charged_steps _ _ _ _ _ _ _ _ _ _ _ Plan)|]. split; [exact Routes|].
  pose proof (no_diagnostic_when_fitting _ _ _ _ _ _ _ _ _ _ _ _ _ x y I J Walk Good) as No.
  destruct (fitting_walk _ _ _ _ _ _ _ _ _ _ _ _ _ _ x y _ _ I J Good Plan Walk)
    as [[Done [Count End]]|(e & Done & Bad)]; subst how.
  - left. unfold delivered in Source, Checker. rewrite No in Source, Checker.
    rewrite End in Exits. destruct Exits as [_ [_ (f & g & t & Pair & Output)]].
    split; [exact Count|]. split; [exact Source|]. split; [exact Checker|].
    exists f,g,t. exact (conj Pair (conj Value Output)).
  - right. exists e. exact (conj Bad (conj Source Checker)).
Qed.
