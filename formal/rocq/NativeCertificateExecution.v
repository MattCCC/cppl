(* Operational successful-execution relation for the certificate Checker in
   kernel/src/certificate.cpp. The active constraint stack is a vector, not an
   assumed list; both child calls must return and both pushes must be popped.
   The Farkas leaf uses the storage-level map accumulation. Native uint32_t
   depths, size_t counters and int64_t split fields are represented only on
   their defined, nonwrapping domain. The relation is not yet a theorem about
   the C++ frontend or every machine execution of Checker::check. *)
From Stdlib Require Import List Bool Arith ZArith Lia.
From CppL Require Import NativeExecution NativeContainers Certificate
  NativeArithmeticCertificate NativeMapCertificate.
Import ListNotations.
Local Open Scope nat_scope.

Record certificate_limits := {
  certificate_max_nodes : nat;
  certificate_max_depth : nat;
  certificate_size_max : nat
}.
Record certificate_state := {
  certificate_active : vector_state constraint;
  certificate_nodes : nat
}.
Definition active_constraints s := vector_values (certificate_active s).
Definition change_active s v := {| certificate_active := v; certificate_nodes := certificate_nodes s |}.
Definition certificate_enter L depth s : option certificate_state :=
  if (certificate_nodes s <? certificate_size_max L) &&
     (certificate_nodes s <? certificate_max_nodes L) &&
     (depth <=? certificate_max_depth L)
  then Some {| certificate_active := certificate_active s;
               certificate_nodes := S (certificate_nodes s) |}
  else None.
Lemma enter_preserves_active : forall L d s t,
  certificate_enter L d s = Some t -> active_constraints t = active_constraints s.
Proof.
  intros L d s t E. unfold certificate_enter in E.
  destruct ((certificate_nodes s <? certificate_size_max L) &&
    (certificate_nodes s <? certificate_max_nodes L) && (d <=? certificate_max_depth L));
    [inversion E; reflexivity|discriminate].
Qed.
Lemma enter_budget_exact : forall L d s t,
  certificate_enter L d s = Some t ->
  certificate_nodes t = S (certificate_nodes s) /\
  certificate_nodes t <= certificate_max_nodes L /\
  certificate_nodes t <= certificate_size_max L /\ d <= certificate_max_depth L.
Proof.
  intros L d s t E. unfold certificate_enter in E.
  destruct ((certificate_nodes s <? certificate_size_max L) &&
    (certificate_nodes s <? certificate_max_nodes L) && (d <=? certificate_max_depth L)) eqn:B;
    [|discriminate]. inversion E; subst t. repeat rewrite andb_true_iff in B.
  destruct B as [[C N] D]. apply Nat.ltb_lt in C,N. apply Nat.leb_le in D.
  simpl. repeat split; lia.
Qed.
Lemma push_active_value : forall s row cap v,
  vector_push row cap None (certificate_active s) = Returned v tt ->
  active_constraints (change_active s v) = active_constraints s ++ [row].
Proof. intros. unfold active_constraints, change_active. simpl. eapply vector_push_values; eauto. Qed.
Lemma removelast_snoc : forall A (xs : list A) x, removelast (xs ++ [x]) = xs.
Proof.
  intros A xs. induction xs as [|a xs IH]; intros x; [reflexivity|].
  destruct xs as [|b xs]; [reflexivity|]. simpl. f_equal. apply IH.
Qed.

Section CertificateRun.
Variable sys : system.
Variable limits : certificate_limits.
Inductive certificate_returns : nat -> certificate_state -> certificate -> certificate_state -> Prop :=
| RunSum : forall depth s entered ms,
    certificate_enter limits depth s = Some entered ->
    map_farkas (active_constraints entered) ms = true ->
    certificate_returns depth s (FarkasSum ms) entered
| RunSplit : forall depth s entered mid finish ts k low high,
    certificate_enter limits depth s = Some entered ->
    increasing_vars ts (nvars sys) = true -> fits_i64 k = true ->
    forallb (fun vc => fits_i64 (snd vc)) ts = true ->
    certificate_descends depth entered {| terms := ts; constant := k |} low mid ->
    certificate_descends depth mid (negate_plus_one {| terms := ts; constant := k |}) high finish ->
    certificate_returns depth s (IntegerSplit ts k low high) finish
| RunDisjunction : forall depth s entered mid finish i a b left right,
    certificate_enter limits depth s = Some entered ->
    nth_error (disjunctions sys) i = Some (a,b) ->
    certificate_descends depth entered a left mid ->
    certificate_descends depth mid b right finish ->
    certificate_returns depth s (DisjunctionCases i left right) finish
with certificate_descends : nat -> certificate_state -> constraint -> certificate -> certificate_state -> Prop :=
| RunDescend : forall depth s row cert cap pushed child popped,
    (Z.of_nat depth < 2^32-1)%Z ->
    vector_push row cap None (certificate_active s) = Returned pushed tt ->
    certificate_returns (S depth) (change_active s pushed) cert child ->
    vector_pop (certificate_active child) = Returned popped tt ->
    certificate_descends depth s row cert (change_active child popped).
Scheme certificate_return_ind := Induction for certificate_returns Sort Prop
  with certificate_descend_ind := Induction for certificate_descends Sort Prop.
Combined Scheme certificate_mutual_ind from certificate_return_ind, certificate_descend_ind.

Theorem certificate_execution_refinement :
  (forall depth s cert t, certificate_returns depth s cert t ->
    native_refutes sys (active_constraints s) cert = true /\ active_constraints t = active_constraints s) /\
  (forall depth s row cert t, certificate_descends depth s row cert t ->
    native_refutes sys (active_constraints s ++ [row]) cert = true /\ active_constraints t = active_constraints s).
Proof.
  apply certificate_mutual_ind.
  - intros depth s entered ms E M. pose proof (enter_preserves_active _ _ _ _ E) as A.
    split; [cbn [native_refutes]; rewrite <- A; now apply map_farkas_refines|exact A].
  - intros depth s entered mid finish ts k low high E I K T D1 [C1 R1] D2 [C2 R2].
    pose proof (enter_preserves_active _ _ _ _ E) as A.
    rewrite A in C1,R1. rewrite R1 in C2,R2. split.
    + cbn [native_refutes]. now rewrite I,K,T,C1,C2.
    + exact R2.
  - intros depth s entered mid finish i a b left right E N D1 [C1 R1] D2 [C2 R2].
    pose proof (enter_preserves_active _ _ _ _ E) as A.
    rewrite A in C1,R1. rewrite R1 in C2,R2. split.
    + cbn [native_refutes]. now rewrite N,C1,C2.
    + exact R2.
  - intros depth s row cert cap pushed child popped B Push D [C R] Pop.
    pose proof (push_active_value _ _ _ _ Push) as A.
    rewrite A in C,R. split; [exact C|].
    change (vector_values popped = active_constraints s).
    rewrite (vector_pop_values _ _ _ Pop).
    change (vector_values (certificate_active child) = active_constraints s ++ [row]) in R.
    rewrite R. apply removelast_snoc.
Qed.
Theorem certificate_returns_exact : forall depth s cert t,
  certificate_returns depth s cert t -> refutes sys (active_constraints s) cert = true.
Proof.
  intros depth s cert t E. apply native_refutes_refines.
  exact (proj1 (proj1 certificate_execution_refinement _ _ _ _ E)).
Qed.
Theorem certificate_execution_sound : forall depth s cert t sg,
  certificate_returns depth s cert t -> Forall (sat sg) (active_constraints s) ->
  (forall a b, In (a,b) (disjunctions sys) -> sat sg a \/ sat sg b) -> False.
Proof.
  intros depth s cert t sg E H D. eapply refutes_sound; [eapply certificate_returns_exact; exact E|exact H|exact D].
Qed.
End CertificateRun.
