From Stdlib Require Import List String Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations
  NativeCxxDepth NativeCxxProgramDepth NativeCxxOperandSelection NativeCxxSyntax NativeCxxParser
  NativeCxxSemantics NativeCxxEquations NativeKernelProgram NativeKernelDepth
  NativeKernelEntryOrder NativeKernelCallSites NativeKernelVariableOrder NativeKernelFloatFactoryResults.
From CppL Require Import NativeKernelDirectDepths NativeKernelDirectReplay NativeKernelMotivePrediction.
From CppL Require Import NativeKernelPredictedCalls NativeKernelComparisonExits NativeKernelOuterPrediction NativeKernelLogic.
From CppL Require Import NativeKernelRunRequests NativeKernelFiniteReplay NativeKernelDirectCutoff.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


(* Either the model's answer is delivered or an actual platform service
   rejects a request. None is the model's substitution failure. *)
Inductive delivery (E : platform) (M : heap) (n : nat) (p : option rv) :
    outcome state rv -> Prop :=
| ValueDelivered : forall t r, memory t = M -> n <= next t -> p = Some r ->
    delivery E M n p (Returned t r)
| IndexRejected : forall t, memory t = M -> n <= next t -> p = None ->
    delivery E M n p (Raised t SubstitutionFailure)
| RequestRejected : forall t e, memory t = M -> n <= next t ->
    only_allocation e -> served E e -> delivery E M n p (Raised t e).

Definition delivers E M n p (m : exec rv) :=
  exists k o, cutoff m (State M n) k o /\ delivery E M n p o.

Theorem predicted_delivery : forall E M n p m, depths_valid E m ->
  predicted_call M n p m -> delivers E M n p m.
Proof.
  intros * Depth [o [[d End] Ok]]. specialize (End d (le_n d)).
  destruct (answer_cutoff _ _ Depth _ _ _ End) as [k Shape]. exists k,o.
  split;[exact Shape|]. destruct o as [t r|t e| |];try contradiction.
  - destruct Ok as [Heap [Ge Answer]]. exact (ValueDelivered _ _ _ _ _ _ Heap Ge Answer).
  - destruct Ok as [Heap [Ge [Alloc|[-> Bad]]]].
    + exact (RequestRejected _ _ _ _ _ _ Heap Ge Alloc (depth_storage _ _ Depth _ _ _ _ End Alloc)).
    + exact (IndexRejected _ _ _ _ _ Heap Ge Bad).
Qed.

Lemma delivered_exit : forall E M n p m, delivers E M n p m ->
  forall d o, m d (State M n) = Some o -> delivery E M n p o.
Proof.
  intros * (k & v & Cut & Good) d o End.
  destruct (proj1 (cutoff_result _ _ _ _ Cut d o) End) as [_ <-]. exact Good.
Qed.

Lemma delivery_selected : forall E M n p pick us k,
  (forall order run, arranged rv us order run ->
    delivers E M n p (NativeCxxOrderBridge.begun_run us run k)) ->
  delivers E M n p (NativeCxxOrderBridge.begun_run us (selected pick us) k).
Proof.
  intros * Every.
  destruct (selected_run pick us k (NativeCxxOrderBridge.started us (State M n)))
    as (order & run & Plan & AtDepth).
  destruct (Every order run Plan) as (h & o & Cut & Good). exists h,o. split;[|exact Good].
  intros d. unfold NativeCxxOrderBridge.begun_run. rewrite AtDepth. exact (Cut d).
Qed.

Theorem orders_deliver : forall id f i es E env M n,
  In (id,f) kernel_functions -> In (i,es) (body_sites f) ->
  below n M -> comparison_ready id f i es env M -> valid_environment E env ->
  exists p, forall m, outer_choice E f env i es m -> delivers E M n p m.
Proof.
  intros * Owner Site Fresh Ready Good.
  destruct (checked_outer_prediction _ _ _ _ E _ _ _ Owner Site Fresh Ready) as [p Calls].
  exists p. intros m Choice.
  exact (predicted_delivery E M n p m
    (choice_valid E f env i es Good (body_site_clean _ _ _ _ Owner Site) m Choice) (Calls m Choice)).
Qed.

Theorem selections_deliver : forall id f i es E env M n,
  In (id,f) kernel_functions -> In (i,es) (body_sites f) ->
  below n M -> comparison_ready id f i es env M -> valid_environment E env ->
  let us := entry_roles E (kernel E) f env es in
  exists p, forall pick, delivers E M n p
    (NativeCxxOrderBridge.begun_run us (selected pick us) (kernel E i)).
Proof.
  intros * Owner Site Fresh Ready Good us.
  destruct (orders_deliver id f i es E env M n Owner Site Fresh Ready Good) as [p Every].
  exists p. intros pick. apply delivery_selected. intros order run Plan.
  apply Every. right. now exists order,run.
Qed.

Definition refusal (o : outcome state rv) :=
  match o with Raised _ e => only_allocation e | _ => False end.

Definition answer_of (o : outcome state rv) : option rv :=
  match o with Returned _ r => Some r | _ => None end.

Definition answer_state (o : outcome state rv) :=
  match o with Returned t _ | Raised t _ => Some t | _ => None end.

Theorem delivery_frame : forall E M n p o, delivery E M n p o ->
  exists t, answer_state o = Some t /\ memory t = M /\ n <= next t.
Proof. intros * Good. destruct Good;exists t;now repeat split. Qed.

Theorem delivery_model : forall E M n p o, delivery E M n p o ->
  (refusal o /\ exists t e, o = Raised t e /\ served E e) \/
  (~refusal o /\ answer_of o = p).
Proof.
  intros * Step. destruct Step as [t r Heap Ge ->|t Heap Ge ->|t e Heap Ge Request Service].
  - right. split;[unfold refusal;auto|reflexivity].
  - right. split;[unfold refusal,only_allocation;discriminate|reflexivity].
  - left. split;[exact Request|]. now exists t,e.
Qed.

Definition response (p : option rv) t : outcome state rv :=
  match p with Some r => Returned t r | None => Raised t SubstitutionFailure end.

Lemma delivered_response : forall E M n p o, delivery E M n p o -> ~refusal o ->
  exists t, o = response p t /\ memory t = M /\ n <= next t.
Proof.
  intros * Step Free. destruct Step as [t r Heap Ge ->|t Heap Ge ->|t e Heap Ge Request Service].
  - exists t. now repeat split.
  - exists t. now repeat split.
  - exfalso. exact (Free Request).
Qed.

Theorem deliveries_agree : forall E M n p m k d h o v,
  delivers E M n p m -> delivers E M n p k ->
  m d (State M n) = Some o -> k h (State M n) = Some v ->
  ~refusal o -> ~refusal v ->
  exists t u, o = response p t /\ v = response p u /\ memory t = memory u.
Proof.
  intros * A B X Y R S.
  destruct (delivered_response _ _ _ _ _ (delivered_exit _ _ _ _ _ A _ _ X) R) as (t & -> & Heap & _).
  destruct (delivered_response _ _ _ _ _ (delivered_exit _ _ _ _ _ B _ _ Y) S) as (u & -> & Heap' & _).
  exists t,u. repeat split;congruence.
Qed.

Lemma delivered_unfailed : forall E M n p m,
  (forall d t e, m d (State M n) = Some (Raised t e) -> storage_failure e = false) ->
  delivers E M n p m ->
  exists k t, cutoff m (State M n) k (response p t) /\ memory t = M /\ n <= next t.
Proof.
  intros * Safe (k & o & Cut & Post).
  assert (Free : ~refusal o).
  { destruct o as [t r|t e| |];try (intros No;exact No). intros Fail. unfold refusal,only_allocation in Fail.
    rewrite (Safe k t e (cutoff_start _ _ _ _ Cut)) in Fail. discriminate Fail. }
  destruct (delivered_response _ _ _ _ _ Post Free) as (t & -> & Heap & Ge).
  exists k,t. now repeat split.
Qed.

(* q is a text of m, and E grants what its run asks for. *)
Theorem grant_delivery : forall E M n p m q, performs E m q -> grants E q (State M n) -> delivers E M n p m ->
  exists k t, cutoff m (State M n) k (response p t) /\ memory t = M /\ n <= next t.
Proof. intros * Runs Grant. apply delivered_unfailed. exact (granted_outcome E m q _ Runs Grant). Qed.
