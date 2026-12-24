From Stdlib Require Import List String Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations
  NativeCxxDepth NativeCxxProgramDepth NativeCxxOperandSelection NativeCxxSyntax NativeCxxParser
  NativeCxxSemantics NativeCxxEquations NativeKernelProgram NativeKernelDepth
  NativeKernelEntryOrder NativeKernelCallSites NativeKernelVariableOrder NativeKernelFloatFactoryResults.
From CppL Require Import NativeKernelDirectDepths NativeKernelDirectReplay NativeKernelMotivePrediction.
From CppL Require Import NativeKernelRunRequests.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


Definition concrete_exit E t r (o : outcome state rv) :=
  replay_exit t r o /\ match o with Raised _ e => served E e | _ => True end.

Lemma concrete_from_replay : forall E m t r s,
  depths_valid E m -> replayed t r s m -> forall d o,
    m d s = Some o -> concrete_exit E t r o.
Proof.
  intros * Depth Replay d o Done. pose proof (depth_result _ _ Depth _ _ _ Done) as End.
  split;[exact (replay_exits _ _ _ _ Replay o End)|].
  destruct o as [u x|u e| |];try exact I.
  exact (depth_storage _ _ Depth _ _ _ _ Done (proj2 (replay_allocation _ _ _ _ Replay u e End))).
Qed.

Lemma concrete_total : forall E m t r s, depths_valid E m -> replayed t r s m ->
  (exists d o, m d s = Some o) /\ forall d o, m d s = Some o -> concrete_exit E t r o.
Proof.
  intros * Depth Replay. split.
  - destruct Replay as [o [[d End] Good]]. exists d,o. exact (End d (le_n d)).
  - exact (concrete_from_replay _ _ _ _ _ Depth Replay).
Qed.


Lemma choice_valid : forall E f env i es, valid_environment E env -> forallb clean_expr es = true ->
  forall m, outer_choice E f env i es m -> depths_valid E m.
Proof.
  intros * Good Size m [->|(order & run & Plan & ->)].
  - exact (source_valid E f env i es Good Size).
  - apply begun_valid. exact (permutation_valid E f env i es Good Size order run Plan).
Qed.

Definition finite_replay E t r s (m : exec rv) :=
  (exists d o, m d s = Some o) /\ forall d o, m d s = Some o -> concrete_exit E t r o.

Theorem finite_direct : forall id f i es E env M n d t r,
  In (id,f) kernel_functions -> below n M -> recorded_site id f i es env (State M n) ->
  valid_environment E env ->
  row_source E f env i es d (State M n) = Some (Returned t r) ->
  forall m, outer_choice E f env i es m -> finite_replay E t r (State M n) m.
Proof.
  intros * Owner Fresh Input Good Src m Choice.
  pose proof (body_site_clean id f i es Owner (recorded_member _ _ _ _ _ _ Input)) as Clean.
  pose proof (depth_result _ _ (source_valid E f env i es Good Clean) d _ _ Src) as Source.
  exact (concrete_total _ _ _ _ _ (choice_valid E f env i es Good Clean m Choice)
    (site_replay id f i es E env M n Owner Fresh Input t r Source m Choice)).
Qed.

Theorem finite_permutation : forall id f i es E env M n d t r,
  In (id,f) kernel_functions -> below n M -> recorded_site id f i es env (State M n) ->
  valid_environment E env ->
  row_source E f env i es d (State M n) = Some (Returned t r) ->
  let us := entry_roles E (kernel E) f env es in
  forall order, Permutation order us ->
    (exists run, arranged rv us order run) /\
    forall run, arranged rv us order run ->
      finite_replay E t r (State M n) (NativeCxxOrderBridge.begun_run us run (kernel E i)).
Proof.
  intros * Owner Fresh Input Good Src us order Perm.
  pose proof (body_site_clean id f i es Owner (recorded_member _ _ _ _ _ _ Input)) as Clean.
  pose proof (depth_result _ _ (source_valid E f env i es Good Clean) d _ _ Src) as Source.
  split.
  - exact (proj1 (every_permutation id f i es E env M n t r Owner Fresh Input Source order Perm)).
  - intros run Plan. apply (finite_direct _ _ _ _ _ _ _ _ _ _ _ Owner Fresh Input Good Src).
    right. now exists order,run.
Qed.

Theorem finite_selection : forall id f i es E env M n d t r,
  In (id,f) kernel_functions -> below n M -> recorded_site id f i es env (State M n) ->
  valid_environment E env ->
  row_source E f env i es d (State M n) = Some (Returned t r) ->
  let us := entry_roles E (kernel E) f env es in
  forall pick, finite_replay E t r (State M n)
    (NativeCxxOrderBridge.begun_run us (selected pick us) (kernel E i)).
Proof.
  intros * Owner Fresh Input Good Src us pick.
  destruct (selected_run pick us (kernel E i) (NativeCxxOrderBridge.started us (State M n)))
    as (order & run & Plan & AtDepth).
  destruct (finite_direct id f i es E env M n d t r Owner Fresh Input Good Src
    (NativeCxxOrderBridge.begun_run us run (kernel E i))
    (or_intror (ex_intro _ order (ex_intro _ run (conj Plan eq_refl)))))
    as [[h [o Done]] All]. split.
  - exists h,o. unfold NativeCxxOrderBridge.begun_run. rewrite AtDepth. exact Done.
  - intros k v. unfold NativeCxxOrderBridge.begun_run. rewrite AtDepth. exact (All k v).
Qed.

Lemma finite_defined : forall E t r s m, finite_replay E t r s m ->
  forall d, m d s <> Some Undefined /\ m d s <> Some Terminated.
Proof.
  intros * [_ All] d. split;intros End;destruct (All _ _ End) as [Allowed _];inversion Allowed.
Qed.

Lemma finite_return : forall E t r s m, finite_replay E t r s m ->
  forall d u v, m d s = Some (Returned u v) -> memory u = memory t /\ v = r.
Proof.
  intros * [_ All] d u v End. destruct (All _ _ End) as [Allowed _]. now inversion Allowed.
Qed.

Lemma finite_refusal : forall E t r s m, finite_replay E t r s m ->
  forall d u e, m d s = Some (Raised u e) ->
    memory u = memory t /\ only_allocation e /\ served E e.
Proof.
  intros * [_ All] d u e End. destruct (All _ _ End) as [Allowed Grant].
  inversion Allowed;subst. now repeat split.
Qed.

Lemma finite_agreement : forall E t r s m m', finite_replay E t r s m ->
  finite_replay E t r s m' -> forall d h u u' v v',
    m d s = Some (Returned u v) -> m' h s = Some (Returned u' v') ->
    memory u = memory u' /\ v = v'.
Proof.
  intros * L R d h u u' v v' A B.
  destruct (finite_return _ _ _ _ _ L _ _ _ A) as [Heap Value].
  destruct (finite_return _ _ _ _ _ R _ _ _ B) as [Heap' Value'].
  split;congruence.
Qed.

Lemma finite_unfailed : forall E t r s m,
  (forall d u e, m d s = Some (Raised u e) -> storage_failure e = false) ->
  finite_replay E t r s m ->
  (exists d u, m d s = Some (Returned u r) /\ memory u = memory t) /\
  forall d o, m d s = Some o -> exists u, o = Returned u r /\ memory u = memory t.
Proof.
  intros * Safe [[h [a Done]] All].
  assert (Post : forall d o, m d s = Some o -> exists u, o = Returned u r /\ memory u = memory t).
  { intros d o Exit. destruct (All d o Exit) as [Ok _]. destruct Ok as [u Same|u e Same Fail].
    - now exists u.
    - exfalso. unfold only_allocation in Fail. pose proof (Safe d u e Exit). congruence. }
  split;[|exact Post]. destruct (Post h a Done) as (u & -> & Same). now exists h,u.
Qed.

(* p is a text of m, and E grants what its run from s asks for. *)
Theorem finite_granted : forall E t r s m p, performs E m p -> grants E p s ->
  finite_replay E t r s m ->
  (exists d u, m d s = Some (Returned u r) /\ memory u = memory t) /\
  forall d o, m d s = Some o -> exists u, o = Returned u r /\ memory u = memory t.
Proof. intros * Runs Grant. apply finite_unfailed. exact (granted_outcome E m p s Runs Grant). Qed.
