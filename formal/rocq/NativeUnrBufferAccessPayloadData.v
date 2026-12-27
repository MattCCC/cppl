(* Recursive validation retains the stamped reads of a generated
   goal or the original input reference. This property is hereditary
   for the actual field, variant and owner projections. *)
From Stdlib Require Import List Arith Bool ZArith Relations.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxLogic NativeCxxMachine
  NativeCxxOperands NativeCxxHeapLogic
  NativeKernelProgram NativeKernelEncoding NativeKernelSourceDispatch
  NativeKernelSelectorReplacement NativeKernelPathReplacement
  NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrScope
  NativeUnrBufferJoin NativeUnrBufferStack NativeUnrBufferDefinitions NativeUnrBufferActive
  NativeUnrBufferWorld NativeUnrBufferOrigins NativeUnrBufferDirect NativeUnrBufferRoots
  NativeUnrBufferUnwind NativeUnrBufferCountOrigin NativeUnrBufferGeneration NativeUnrBufferRecovery
  NativeUnrBufferRepairShape NativeUnrBufferStoreSites NativeUnrBufferMoveView
  NativeUnrBufferPlacement NativeUnrBufferDamage NativeUnrBufferExchangeRoots
  NativeUnrBufferProjections NativeUnrBufferReview NativeUnrBufferStructural
  NativeUnrBufferPermissions NativeUnrBufferDistance NativeUnrBufferAccessSteps
  NativeUnrBufferConstruction NativeUnrBufferContainerView NativeUnrBufferOperandOrigin
  NativeUnrBufferVisible NativeUnrBufferLinks NativeUnrBufferLexical NativeUnrBufferGrants
  NativeUnrBufferAgreement NativeUnrBufferClosures NativeUnrBufferSelected
  NativeUnrBufferAccessRoute NativeUnrBufferSelectorPointer NativeUnrBufferAccessPayload.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Definition data_node v := payload_node v && subject v.
Definition local_data v := forall route w, path_get route v = Some w -> data_node w = true.
Lemma local_part : forall path v w, path_get path v = Some w -> local_data v -> local_data w.
Proof.
  intros * Get Data q x Read. apply (Data (path ++ q)).
  now rewrite path_get_app, Get.
Qed.

Lemma local_payload : forall v, local_data v -> payload v.
Proof. intros v Data route w Get. exact (proj1 (andb_prop _ _ (Data route w Get))). Qed.

Theorem argument_data : forall i G sigma c K s p v, checking i -> owed i ->
  led i G (sigma,Running c K s) -> argument_slot i p ->
  fetch (memory s) p = Some v -> local_data v.
Proof.
  intros * Check Ow Run Slot Get q w Read. apply andb_true_intro. split.
  - exact (argument_payload _ _ _ _ _ _ _ _ Check Ow Run Slot Get q w Read).
  - pose proof (slot_extends i p q Slot) as Target.
    refine (current_test _ _ _ _ _ _ _ _ subject Check Ow Run Target (or_intror eq_refl) _
      (subject_at_entry _ _ Check Ow Target)).
    unfold fetch in Get |- *. cbn [root NativeCxxValue.path].
    destruct (lookup _ _) as [cl|]; [|discriminate Get].
    unfold current in Get |- *. cbn [version].
    destruct (match version p with Some g => Nat.eqb g (generation cl) | None => true end);
      [|discriminate Get]. now rewrite path_get_app, Get.
Qed.

Definition stamped_local path p :=
  version p = Some 0 /\
  forall suffix c K s v, on_path path (Running c K s) ->
    fetch (memory s) (Place (root p) (Some 0) (NativeCxxValue.path p ++ suffix)) = Some v ->
    local_data v.

Definition validation_slot i a path p :=
  argument_slot i p \/ (write_place i a p /\ stamped_local path p).

Lemma validation_visible : forall i a path p,
  validation_slot i a path p -> visible i p.
Proof.
  intros * [[Old|[New _]]|[[Visible _] _]].
  - now right.
  - now left.
  - exact Visible.
Qed.

Lemma validation_projection : forall i a path p q,
  validation_slot i a path p -> projects p q ->
  (version p = Some 0 -> version q = Some 0) ->
  validation_slot i a path q.
Proof.
  intros * [Part|[Write [Epoch Clean]]] Path Version.
  - left. exact (NativeUnrBufferSelected.projected_slot _ _ _ Part Path).
  - right. split; [exact (write_projection _ _ _ _ Write Path)|].
    split; [exact (Version Epoch)|]. destruct Path as [Root [tail Route]].
    intros * Seen. rewrite Root,Route,<- app_assoc. exact (Clean _ _ _ _ _ Seen).
Qed.

Theorem validation_data {refs : reference_policy} : forall z path i a n G sigma c K s p v,
  linear i z path -> @NativeUnrBufferDistance.pending refs (FirstOn (Via path) z) i a n G sigma (Running c K s) ->
  validation_slot i a path p -> (forall q, reads_writes c q -> q = p) ->
  fetch (memory s) p = Some v -> local_data v.
Proof.
  intros * Whole Try Right Only Read. pose proof Try as (Check & Ow & _ & _ & Run & _).
  destruct Right as [Input|[[_ Away] [Epoch Tree]]].
  - exact (argument_data _ _ _ _ _ _ _ _ Check Ow Run Input Read).
  - destruct (pending_edge path z i a n G sigma _ Try) as (after & Edge).
    { intro Hit. destruct (proj2 (current_access _ _ _ _ _ _ _ Hit)) as (q & Use & Root).
      rewrite (Only q Use) in Root. contradiction. }
    refine (Tree [] _ _ _ _ (ex_intro _ G (ex_intro _ sigma (ex_intro _ after Edge))) _).
    rewrite app_nil_r,<- Epoch. destruct p. exact Read.
Qed.
