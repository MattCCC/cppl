From Stdlib Require Import List Bool Arith ZArith Lia Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform
  NativeCxxMachine NativeCxxRepresentation NativeKernelMemoryImage NativeKernelImageStorage
  NativeKernelSubscriptAllocation NativeKernelRequestService NativeKernelRequestTrace NativeKernelConsultations.
Import ListNotations.

Lemma successful_count : forall E op ds i,
  serve E op i ds = None -> i + length (consultations E op i ds) = final_ask E op i ds.
Proof.
  intros E op ds. induction ds as [|d ds IH]; intros i Ok; [cbn; lia|].
  cbn [serve] in Ok. cbn [consultations final_ask]. unfold next_ask.
  destruct (demand_of E op d) as [a l| |r]; [discriminate|now apply IH|].
  destruct (Z.ltb difference_max (bytes r)); [discriminate|].
  destruct (refuses E op i r); [discriminate|]. cbn [length].
  specialize (IH _ Ok). lia.
Qed.

Lemma consulted_prefix : forall E op i pre d tail r,
  serve E op i pre = None -> demand_of E op d = Ask r ->
  (bytes r <= difference_max)%Z ->
  nth_error (consultations E op i (pre ++ d::tail)) (final_ask E op i pre - i) =
    Some (final_ask E op i pre,r).
Proof.
  intros * Good Ask Fits.
  rewrite consultation_append, Good, nth_error_app2 by
    (pose proof (successful_count _ _ _ _ Good); lia).
  replace (final_ask E op i pre - i - length (consultations E op i pre)) with 0 by
    (pose proof (successful_count _ _ _ _ Good); lia).
  cbn [consultations]. rewrite Ask, (proj2 (Z.ltb_ge _ _) Fits). reflexivity.
Qed.

Theorem consulted_exact : forall E op ds i j r,
  In (j,r) (consultations E op i ds) <->
  exists pre d tail, ds = pre ++ d::tail /\ serve E op i pre = None /\
    demand_of E op d = Ask r /\ (bytes r <= difference_max)%Z /\ j = final_ask E op i pre.
Proof.
  intros E op ds. induction ds as [|x ds IH]; intros i j r.
  - split; [contradiction|]. intros ([|y pre] & d & tail & H & _); discriminate.
  - split.
    + cbn [consultations]. destruct (demand_of E op x) as [a l| |q] eqn:Step.
      * contradiction.
      * intros Read. destruct (proj1 (IH _ _ _) Read) as (pre & d & tail & -> & Good & Ask & Fits & ->).
        exists (x::pre),d,tail. cbn [app serve final_ask]. unfold next_ask. now rewrite Step.
      * destruct (Z.ltb difference_max (bytes q)) eqn:Size; [contradiction|].
        intros [Eq|Later].
        -- injection Eq as <- <-. exists [],x,ds. apply Z.ltb_ge in Size.
           cbn [app final_ask serve]. now repeat split.
        -- destruct (refuses E op i q) eqn:Yes; [contradiction|].
           destruct (proj1 (IH _ _ _) Later) as (pre & d & tail & -> & Good & Ask & Fits & ->).
           exists (x::pre),d,tail. cbn [app serve final_ask]. unfold next_ask. now rewrite Step, Size, Yes.
    + intros (pre & d & tail & Eq & Good & Ask & Fits & ->).
      rewrite Eq. eapply nth_error_In. exact (consulted_prefix E op i pre d tail r Good Ask Fits).
Qed.

Theorem consulted_rejection : forall E op i ds bs pre d b r,
  rejected_at E op i ds bs pre d b r ->
  consultations E op i ds = consultations E op i pre ++ [(final_ask E op i pre,r)] /\
  serve E op i ds = Some AllocationFailure.
Proof.
  intros * [(tail & earlier & later & -> & _ & _ & Ask & Size & _) [Good Denied]].
  rewrite consultation_append, serve_split, Good. cbn [consultations serve].
  assert (Fit : (bytes r <= difference_max)%Z) by lia.
  rewrite Ask, (proj2 (Z.ltb_ge _ _) Fit), Denied. split; reflexivity.
Qed.

Theorem consulted_index_unique : forall E op ds i j r q,
  In (j,r) (consultations E op i ds) -> In (j,q) (consultations E op i ds) -> r = q.
Proof.
  intros * R Q. apply In_nth_error in R as [a R]. apply In_nth_error in Q as [b Q].
  pose proof (consultation_order _ _ _ _ _ _ R) as A.
  pose proof (consultation_order _ _ _ _ _ _ Q) as B.
  cbn in A,B. assert (a = b) by lia. subst b. congruence.
Qed.
