From Stdlib Require Import List String Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations
  NativeCxxDepth NativeCxxProgramDepth NativeCxxOperandSelection NativeCxxSyntax NativeCxxParser
  NativeCxxSemantics NativeCxxEquations NativeKernelProgram NativeKernelDepth
  NativeKernelEntryOrder NativeKernelCallSites NativeKernelVariableOrder NativeKernelFloatFactoryResults.
From CppL Require Import NativeKernelDirectDepths NativeKernelDirectReplay NativeKernelMotivePrediction.
From CppL Require Import NativeKernelFiniteReplay.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


(* A low interpreter limit can produce no answer. Once it produces one,
   increasing the limit never changes either the exit or its state. *)
Definition cutoff (m : exec rv) s n o :=
  forall d, m d s = if Nat.leb n d then Some o else None.


Lemma deeper_answer : forall E m, depths_valid E m -> forall s d o, m d s = Some o ->
  forall h, d <= h -> m h s = Some o.
Proof.
  intros * Step s d o End h Ge. specialize (Step d h Ge s). rewrite End in Step.
  destruct o;[exact Step|exact (proj1 Step)|exact Step|exact Step].
Qed.

Lemma first_answer : forall E m, depths_valid E m -> forall s d o, m d s = Some o ->
  exists k, m k s = Some o /\ forall j, j < k -> m j s = None.
Proof.
  intros E m Depth s d. induction d as [|d IH];intros o Done.
  - exists 0. split;[exact Done|intros;lia].
  - destruct (m d s) as [v|] eqn:Prev.
    + pose proof (deeper_answer E m Depth s d v Prev (S d) ltac:(lia)) as Same.
      rewrite Done in Same. injection Same as ->. apply IH. reflexivity.
    + exists (S d). split;[exact Done|]. intros j Less.
      destruct (m j s) as [v|] eqn:At;[|reflexivity].
      pose proof (deeper_answer E m Depth s j v At d ltac:(lia)) as Same. congruence.
Qed.

Theorem answer_cutoff : forall E m, depths_valid E m -> forall s d o, m d s = Some o ->
  exists n, cutoff m s n o.
Proof.
  intros * Depth s d o Done. destruct (first_answer _ _ Depth _ _ _ Done) as (n & Start & Before).
  exists n. intros h. destruct (Nat.leb n h) eqn:Test.
  - exact (deeper_answer _ _ Depth _ _ _ Start _ (proj1 (Nat.leb_le _ _) Test)).
  - exact (Before _ (proj1 (Nat.leb_gt _ _) Test)).
Qed.

Lemma cutoff_start : forall m s n o, cutoff m s n o -> m n s = Some o.
Proof. intros * C. rewrite C,Nat.leb_refl. reflexivity. Qed.

Theorem cutoff_unique : forall m s n o j a, cutoff m s n o -> cutoff m s j a -> n = j /\ o = a.
Proof.
  intros * L R. pose proof (cutoff_start _ _ _ _ L) as A. pose proof (cutoff_start _ _ _ _ R) as B.
  rewrite R in A. rewrite L in B.
  destruct (Nat.leb j n) eqn:JN;[|discriminate]. destruct (Nat.leb n j) eqn:NJ;[|discriminate].
  apply Nat.leb_le in JN,NJ. split;[lia|congruence].
Qed.

Lemma cutoff_result : forall m s n o, cutoff m s n o -> forall d v,
  m d s = Some v <-> n <= d /\ o = v.
Proof.
  intros * C d v. rewrite C. destruct (Nat.leb n d) eqn:Test.
  - apply Nat.leb_le in Test. split;[intros;split;congruence|intros [_ ->];reflexivity].
  - apply Nat.leb_gt in Test. split;[discriminate|intros;lia].
Qed.

Theorem order_cutoff : forall id f i es E env m,
  In (id,f) kernel_functions -> In (i,es) (body_sites f) ->
  valid_environment E env -> outer_choice E f env i es m ->
  forall s d o, m d s = Some o -> exists n, cutoff m s n o.
Proof.
  intros * Owner Site Good Choice.
  exact (answer_cutoff E m (choice_valid E f env i es Good (body_site_clean _ _ _ _ Owner Site) m Choice)).
Qed.

Theorem selection_cutoff : forall id f i es E env pick,
  In (id,f) kernel_functions -> In (i,es) (body_sites f) ->
  valid_environment E env ->
  let m := selected pick (entry_roles E (kernel E) f env es) (kernel E i) in
  forall s d o, m d s = Some o -> exists n, cutoff m s n o.
Proof.
  intros * Owner Site Good.
  exact (answer_cutoff E _ (selected_valid E f env i es Good (body_site_clean _ _ _ _ Owner Site) pick)).
Qed.

Theorem replay_cutoff : forall E m t r s, depths_valid E m -> finite_replay E t r s m ->
  exists n o, cutoff m s n o /\ concrete_exit E t r o.
Proof.
  intros * Depth [[d [o Done]] Exit]. destruct (answer_cutoff _ _ Depth _ _ _ Done) as [n Start].
  exists n,o. exact (conj Start (Exit _ _ Done)).
Qed.
