(* The result of check passes through a by-value parameter and
   returns to the caller. Use one allocation for the conversion, the
   written moves and recovery. Unwind the two client cells in order. *)
From Stdlib Require Import List ZArith Arith.
From CppL Require Import Syntax NativeExecution NativeCxxValue NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxHeap NativeCxxHeapLogic
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding KernelEntry NativeObligations
  NativeSourceOctets NativeUnrTarget NativeUnrBufferMachine NativeUnrTableMachine
  NativeUnrTableLibrary NativeUnrTableLogic NativeUnrTableNames NativeUnrTableTree
  NativeUnrSpecialLibrary NativeUnrSpecialSource NativeUnrSpecialGoals NativeUnrSpecialValues
  NativeUnrSpecialStores NativeUnrSpecialCopy NativeUnrSpecialEffects NativeUnrSpecialMove
  NativeUnrSpecialEnd NativeUnrSpecialContext NativeUnrSpecialAcceptanceStorage
  NativeUnrSpecialAcceptance NativeUnrSpecialReturn NativeUnrSpecialRecovery
  NativeUnrCapabilityMove NativeUnrValueMoves NativeUnrReturnMoves NativeUnrHost NativeUnrRun.
From CppL Require NativeUnrRepeatedPublication NativeUnrReturnCopies.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* The inner destructor releases its blocks on both paths of recovery.
   Release its cell, then read the moved-from object from the outer one. *)
Definition unwind E h b z := forall k K,
  reach E kernel_special
    (TRunning (peek (Raw (at_cell (next (client b)))) (fun w => TDelete w k)) K z)
    (fun ns y => ns = [] /\ exists d s, y = TRunning k K d /\
      restored h d /\ numbered d /\ autos d = autos z /\
      release (next (client b)) (client d) = Some s /\
      s = State (memory (client b)) (next (client z)) /\
      dispose E h (with_client s d)).

Lemma unwind_after : forall E h b z, blocks b = blocks h ->
  placed_result h C.emptied b -> dispose E b z -> unwind E h b z.
Proof.
  intros E h b z B Cell End k K. eapply reach_mono; [exact (End k K)|].
  intros ns y (-> & d & -> & Back & N & Au & Release).
  unfold restored in Back. rewrite B in Back.
  split; [reflexivity|]. exists d, (State (memory (client b)) (next (client z))).
  split; [reflexivity|]. split; [exact Back|]. split; [exact N|]. split; [exact Au|].
  split; [exact Release|]. split; [reflexivity|].
  eapply dispose_result with (v := VMoved) (A := []) (w := C.emptied);
    [exact Cell|exact N| |constructor|rewrite without_nil; exact Back].
  exact (conj eq_refl (conj eq_refl (conj eq_refl (conj emptied_hollow eq_refl)))).
Qed.

(* The special interpreter keeps parameters in autos. Synchronize
   the client clock at the release in returned_parameter. *)
Definition resumed E h n P p r t :=
  let b := HStore (client (ticked t)) (autos t) (blocks h) (operation t) (asked t) in
  release (next (client t)) (A.born (wrapped true (payload P r true)) (client t)) =
    Some (client b) /\
  next (client b) = S (S (next (client h))) /\
  placed_result h C.emptied b /\ enlarged n b (ticked t) /\
  caller E b n P p r (ticked t) /\
  forall z, dispose E b z -> unwind E h b z.

Lemma resume_after : forall E h n P p r u t,
  let x := wrapped true (payload P r true) in
  let w := wrapped true (C.acceptance_object p r true) in
  let q := at_cell (next (client u)) in
  numbered h -> client u = client h -> enlarged n h u ->
  received x (at_source u u w) (Raw q) w (wrapped true C.emptied) eq
    (seq (next (blocks h)) n) t ->
  resumed E h n P p r t.
Proof.
  intros E h n P p r u t x w q Nu Cl G (Left & _ & _ & Rep & _).
  destruct (leaves_clocks _ _ _ _ Left) as (_ & _ & Clock & _).
  destruct (leaves_put_at (Raw q) _ _ _ eq_refl Left) as (d & Put & Age).
  destruct (raw_write (next (client u)) 0 w _ (at_source u u w) _ (lookup_cons_eq _ _ _) Put)
    as (Bl & _ & j & M).
  apply aged_later in Age as [i ->].
  unfold resumed. cbn [later client blocks] in Clock, M, Rep |- *.
  assert (Place : placed_result h C.emptied d).
  { exists (j + 0). rewrite M. cbn [at_source client A.born memory]. rewrite update_cons_eq, Cl. reflexivity. }
  assert (More : enlarged n h d).
  { unfold enlarged. rewrite Bl. exact G. }
  split.
  - unfold release. cbn [A.born next memory]. rewrite Nat.eqb_refl. reflexivity.
  - split.
    + change (S (next (client d)) = S (S (next (client h)))). rewrite Clock. cbn [at_source client A.born next]. now rewrite Cl.
    + split; [exact Place|]. split; [exact More|]. split.
      * eapply caller_observed; [exact Nu|exact More|reflexivity|reflexivity|apply Nat.le_refl|exact (Rep I)].
      * intros z End. eapply unwind_after; [reflexivity|exact Place|exact End].
Qed.

Definition forwarded E h n P p r u :=
  let x := wrapped true (payload P r true) in
  let w := wrapped true (C.acceptance_object p r true) in
  let q := at_cell (next (client u)) in
  let s := A.born x (client u) in
  let b := at_source u u w in
  let cells := seq (next (blocks h)) n in
  NativeUnrReturnCopies.physical_copy b q (result_type true) x w cells
    (NativeUnrReturnCopies.copied_claim P r)
    (NativeUnrReturnCopies.recorded (A.born (payload P r true) (client u)) (payload P r true)) /\
  NativeUnrReturnCopies.const_return b q (result_type true) x w cells (NativeUnrReturnCopies.copied_claim P r) /\
  returned_by_name s q x b (Raw q) w (wrapped true C.emptied) eq cells (result_type true) /\
  forall t, received x b (Raw q) w (wrapped true C.emptied) eq cells t ->
    resumed E h n P p r t.

Definition returned_publication c result v t :=
  forall a D op j, let h := HStore t a D op j in numbered h ->
  exists P n z p, let r := revision c in
    result = RVal (wrapped true (payload P r true)) /\
    C.claim (payload P r true) = Some (v,r) /\
    enlarged n h z /\ numbered z /\ conversion (machine c) h n z P p r true /\
    let w := C.acceptance_object p r true in
    let init := HStore t a (blocks z) op j in
    forall k K, reach (machine c) kernel_special (TRunning (into_expected w k) K init)
      (fun ns y => ns = [] /\ exists u,
        y = TRunning (k (wrapped true w)) K u /\ aged init u /\ numbered u /\
        forwarded (machine c) h n P p r u).

Theorem return_then_recover : forall c result v t,
  publication_returns c result v -> returned_publication c result v t.
Proof.
  intros c result v t Returns a D op j h Nu.
  destruct (Returns h) as (P & n & z & p & Eq & Claim & G & Convert & Return).
  destruct (Convert Nu) as [Nz Run].
  exists P, n, z, p. split; [exact Eq|]. split; [exact Claim|].
  split; [exact G|]. split; [exact Nz|]. split; [exact Run|].
  intros w init k K. eapply reach_mono; [exact (proj2 Run k K)|].
  intros ns y (-> & u & -> & Age & N & Heap & _).
  split; [reflexivity|]. exists u. split; [reflexivity|]. split; [exact Age|]. split; [exact N|].
  destruct Age as (Cl & Bl & _).
  unfold forwarded.
  assert (Here : settled_at (at_source u u (wrapped true w))
      (Raw (at_cell (next (client u)))) (wrapped true w)).
  { eapply raw_cell. apply lookup_cons_eq. }
  destruct (NativeUnrReturnCopies.copy_published P (revision c) p (at_source u u (wrapped true w))
    (at_cell (next (client u))) _ (client u) N (proj1 Here) Heap eq_refl)
    as [Copy Local].
  split; [exact Copy|]. split; [exact (Local Here (seq_NoDup _ _))|].
  split.
  - apply Return.
    + eapply fetch_cell. apply lookup_cons_eq.
    + exact Here.
    + intros i _. cbn [at_source blocks]. now rewrite Bl.
  - intros d Received. eapply resume_after; [exact Nu|exact Cl| |exact Received].
    unfold enlarged. rewrite Bl. exact G.
Qed.

Theorem checked_return : forall c im s es u t result v,
  start source_host source_octets entry_point s ->
  observe_arguments source_host s = Some (Check c im) ->
  NativeUnrTarget.path source_host s es u ->
  observe_exit source_host u = Some (Returned t result) -> verdict_of result = Publishes v ->
  returned_publication c result v t.
Proof.
  intros c im s es u t result v Start Args Path Exit Verdict.
  exact (return_then_recover _ _ _ _
    (proj2 (proj2 (source_returns _ _ _ _ _ _ _ _ Start Args Path Exit Verdict)))).
Qed.

(* The later match identifies one call, down to its outcome and
   trace, including the storage and cleanup of its returned object. *)
Definition traced ds token seen w v :=
  exists c es t, let r := NativeUnrRepeatedPublication.accepted_result w in
    In (c,es,Returned t r) seen /\ definitions c = ds /\ revision c = Some token /\
    NativeUnrRepeatedPublication.ran_check c es (Returned t r) /\
    publication c r v /\ NativeUnrOwnedPublication.owned c r v t /\ publication_returns c r v /\
    returned_publication c r v t.

Corollary history_return : forall ds token seen w v,
  NativeUnrRepeatedPublication.published ds token seen w v ->
  traced ds token seen w v.
Proof.
  intros ds token seen w v (c & es & t & Observed & Ds & Rev & Pub & Own & Returns & Run).
  exists c, es, t. split; [exact Observed|]. split; [exact Ds|]. split; [exact Rev|].
  split; [exact Run|]. split; [exact Pub|]. split; [exact Own|].
  exact (conj Returns (return_then_recover _ _ _ _ Returns)).
Qed.
