(* Proof-level boundary accounting. Reuse the release's actual trust/status
   representation when instantiating the predicates. An external boundary
   is not transformed into a checked proof merely by being listed. *)
From Stdlib Require Import List Bool Arith.
From CppL Require Import RefinementTrace.
Import ListNotations.
Import TraceRefinement.
Module BoundariesRefinement.
Section Boundary.
Context {Site Evidence : Type}.
Variable sites : list Site.
Variable witness : Site -> option Evidence.
Variable check : Site -> Evidence -> bool.
Variable external_allowed : Site -> bool.
Variable supported : Site -> bool.
Variable obligation : Site -> Prop.
Definition locally_checked site :=
  match witness site with Some w => check site w | None => false end.
Definition strict_site site := supported site && locally_checked site.
Definition conditional_site site := supported site && (locally_checked site || external_allowed site).
Definition strict_domain := forallb strict_site sites.
Definition conditional_domain := forallb conditional_site sites.
Definition external_dependency site := In site sites /\ locally_checked site = false /\ external_allowed site = true.
Theorem strict_never_uses_external : strict_domain = true -> forall site, In site sites ->
  supported site = true /\ exists w, witness site = Some w /\ check site w = true.
Proof.
  intros H site J. unfold strict_domain in H. rewrite forallb_forall in H.
  specialize (H site J). unfold strict_site, locally_checked in H.
  apply andb_true_iff in H as [S C]. split; [exact S|].
  destruct (witness site) as [w|] eqn:W; [exists w; auto|discriminate].
Qed.
Theorem unsupported_refuses : forall site, In site sites -> supported site = false ->
  conditional_domain = false /\ strict_domain = false.
Proof.
  intros site J S. split.
  - destruct conditional_domain eqn:D; [|reflexivity].
    unfold conditional_domain in D. rewrite forallb_forall in D. specialize (D site J).
    unfold conditional_site in D. rewrite S in D. discriminate.
  - destruct strict_domain eqn:D; [|reflexivity].
    unfold strict_domain in D. rewrite forallb_forall in D. specialize (D site J).
    unfold strict_site in D. rewrite S in D. discriminate.
Qed.
Theorem conditional_requires_checked_or_external : conditional_domain = true ->
  forall site, In site sites -> supported site = true /\
  ((exists w, witness site = Some w /\ check site w = true) \/ external_dependency site).
Proof.
  intros H site J. unfold conditional_domain in H. rewrite forallb_forall in H.
  specialize (H site J). unfold conditional_site in H. apply andb_true_iff in H as [S K].
  split; [exact S|]. destruct (locally_checked site) eqn:C.
  - left. unfold locally_checked in C. destruct (witness site) as [w|] eqn:W;
      [exists w; auto|discriminate].
  - right. simpl in K. unfold external_dependency. auto.
Qed.
Hypothesis checker_sound : forall site w, check site w = true -> obligation site.
Theorem strict_discharge : strict_domain = true -> forall site, In site sites -> obligation site.
Proof.
  intros H site J. destruct (strict_never_uses_external H site J) as [_ [w [_ K]]]. eapply checker_sound; eauto.
Qed.
Theorem conditional_discharge : conditional_domain = true ->
  (forall site, external_dependency site -> obligation site) ->
  forall site, In site sites -> obligation site.
Proof.
  intros H External site J. destruct (conditional_requires_checked_or_external H site J) as [_ [[w [_ K]]|D]].
  - eapply checker_sound; eauto.
  - now apply External.
Qed.
(* Every conditional theorem carries the assumptions of the unresolved
   external boundaries; if they disappear, strict discharge applies. *)
Theorem strict_has_no_external_dependency : strict_domain = true -> forall site, ~ external_dependency site.
Proof.
  intros H site [J [C E]]. destruct (strict_never_uses_external H site J) as [_ [w [W K]]].
  unfold locally_checked in C. rewrite W,K in C. discriminate.
Qed.
End Boundary.
End BoundariesRefinement.
