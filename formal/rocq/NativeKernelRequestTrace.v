From Stdlib Require Import List Bool Arith Lia ZArith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform
  NativeCxxMachine NativeCxxRepresentation NativeKernelMemoryImage NativeKernelImageStorage
  NativeKernelCopyDemands NativeKernelRequestService NativeKernelImageSlices.
Import ListNotations.

Local Open Scope Z_scope.

Definition request_image E op ds bs :=
  scan_blocks bs && matches (meets_request E op) ds bs.

Definition request_site E op ds bs pre d b r :=
  exists tail earlier later,
    ds = pre ++ d::tail /\ bs = earlier ++ b::later /\
    length earlier = length pre /\
    demand_of E op d = Ask r /\
    bytes r <= extent b <= difference_max /\ (aligned r | base b).

Lemma request_block_bound : forall earlier b later,
  scan_blocks (earlier ++ b::later) = true -> extent b <= difference_max.
Proof.
  induction earlier as [|a earlier IH]; intros b later S.
  - cbn [app scan_blocks] in S. unfold room_between in S. rewrite !andb_true_iff in S.
    apply Z.leb_le. tauto.
  - cbn [app scan_blocks] in S. apply andb_true_iff in S as [_ S]. now apply (IH _ later).
Qed.

Lemma request_split : forall E op pre d tail bs,
  request_image E op (pre ++ d::tail) bs = true ->
  exists earlier b later,
    bs = earlier ++ b::later /\ length earlier = length pre /\
    fits_request E op d b /\ extent b <= difference_max.
Proof.
  intros * R. unfold request_image in R. apply andb_true_iff in R as [Scan M].
  rewrite match_cut in M. destruct M as [L C].
  destruct (skipn (length pre) bs) as [|b later] eqn:Cut; [discriminate|].
  cbn [matches] in C. rewrite andb_true_iff, meets_request_exact in C.
  pose proof (matches_length _ _ _ _ _ L) as Len.
  pose proof (firstn_skipn (length pre) bs) as Parts. rewrite Cut in Parts.
  exists (firstn (length pre) bs), b, later.
  split; [symmetry; exact Parts|]. split; [symmetry; exact Len|].
  split; [tauto|]. apply (request_block_bound (firstn (length pre) bs) b later). now rewrite Parts.
Qed.

Theorem request_site_covered : forall E op ds bs pre d tail r,
  request_image E op ds bs = true -> ds = pre ++ d::tail -> demand_of E op d = Ask r ->
  exists b, request_site E op ds bs pre d b r.
Proof.
  intros * R -> Ask. destruct (request_split _ _ _ _ _ _ R) as (xs & b & ys & Eq & N & Fit & U).
  unfold fits_request in Fit. rewrite Ask in Fit. exists b, tail, xs, ys. tauto.
Qed.

Definition rejected_at E op i ds bs pre d b r :=
  request_site E op ds bs pre d b r /\
  serve E op i pre = None /\ refuses E op (final_ask E op i pre) r = true.

Theorem rejection_exact : forall E op ds bs i e,
  request_image E op ds bs = true ->
  (serve E op i ds = Some e <->
   e = AllocationFailure /\ exists pre d b r, rejected_at E op i ds bs pre d b r).
Proof.
  intros * R. split.
  - intro Fail. destruct (first_refusal _ _ _ _ _ Fail) as [pre [d [tail [Eq [Good Bad]]]]].
    subst ds. destruct (request_split _ _ _ _ _ _ R) as (xs & b & ys & Parts & Len & Fit & U).
    rewrite (fitting_service _ _ _ _ _ Fit U) in Bad.
    destruct (demand_of E op d) as [a l| |r] eqn:Ask; try discriminate.
    destruct (refuses E op _ r) eqn:Denied; [|discriminate].
    injection Bad as <-. split; [reflexivity|]. exists pre, d, b, r.
    split; [|auto]. exists tail, xs, ys. unfold fits_request in Fit. rewrite Ask in Fit. tauto.
  - intros [-> [pre [d [b [r [[tail [xs [ys [Eq [_ [_ [Ask [[L U] _]]]]]]]] [Ok Deny]]]]]]].
    rewrite Eq, serve_split, Ok. cbn [serve]. rewrite Ask.
    rewrite (proj2 (Z.ltb_ge difference_max (bytes r)) ltac:(lia)), Deny. reflexivity.
Qed.

Lemma ask_index_bound : forall E op i ds bs pre d b r,
  request_site E op ds bs pre d b r ->
  (i <= final_ask E op i pre < i + length ds)%nat.
Proof.
  intros * [tail [xs [ys [-> _]]]]. rewrite length_app. cbn [length].
  pose proof (final_ask_bounds E op pre i). lia.
Qed.

Theorem grants_exact : forall E op ds bs i,
  request_image E op ds bs = true ->
  (serve E op i ds = None <->
   forall pre d b r, request_site E op ds bs pre d b r ->
     refuses E op (final_ask E op i pre) r = false).
Proof.
  intros * R. split.
  - intros Run pre d b r [tail [xs [ys [Eq [_ [_ [Ask _]]]]]]].
    rewrite Eq in Run. apply serve_prefix in Run as [_ Rest]. cbn [serve] in Rest.
    rewrite Ask in Rest. destruct (difference_max <? bytes r); [discriminate|].
    destruct (refuses E op _ _); [discriminate|reflexivity].
  - intro Grants. destruct (serve E op i ds) as [e|] eqn:S; [|reflexivity].
    apply (proj1 (rejection_exact _ _ _ _ _ _ R)) in S as [_ [pre [d [b [r [Site [_ Refused]]]]]]].
    now rewrite (Grants _ _ _ _ Site) in Refused.
Qed.
