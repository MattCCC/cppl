(* The same apart_paths used for layout intervals also characterizes
   which projections cannot be changed by an update. *)
From Stdlib Require Import List Bool Arith Lia ZArith.
From CppL Require Import NativeCxxValue NativeCxxMachine NativeCxxOperands.
From CppL Require Import NativeKernelSlotReplacement.
From CppL Require Import NativeKernelSelectorReplacement.
From CppL Require Import NativeKernelPathReplacement.
From CppL Require Import NativeKernelPathOrder.
Import ListNotations.
Local Open Scope nat_scope.

Fixpoint divergent p q :=
  match p,q with
  | a::ps,b::qs => if step_same a b then divergent ps qs else true
  | _,_ => false
  end.

Theorem divergent_exact : forall p q, divergent p q = true <-> apart_paths p q.
Proof.
  induction p as [|a ps IH]; intros [|b qs].
  - split;[discriminate|intros [Ne _];exfalso;exact (Ne [] eq_refl)].
  - split;[discriminate|intros [_ Ne];exfalso;exact (Ne (b::qs) eq_refl)].
  - split;[discriminate|intros [Ne _];exfalso;exact (Ne (a::ps) eq_refl)].
  - cbn [divergent]. destruct (step_same a b) eqn:Test.
    + apply step_same_iff in Test. subst b. rewrite IH. split;[|apply apart_tail].
      intros [L R]. split; intros suffix Eq; injection Eq as E;
        [exact (L suffix E)|exact (R suffix E)].
    + assert (Ne : a <> b) by (intro Eq;apply step_same_iff in Eq;congruence).
      split; [|reflexivity]. intros _. split; intros suffix Eq; injection Eq;congruence.
Qed.

Theorem divergent_symmetry : forall p q, divergent p q = divergent q p.
Proof.
  intros p q. apply Bool.eq_true_iff_eq. rewrite !divergent_exact.
  unfold apart_paths. tauto.
Qed.

Theorem divergent_extension : forall p q, divergent p q = true ->
  forall xs ys, divergent (p ++ xs) (q ++ ys) = true.
Proof.
  induction p as [|a ps IH]; intros [|b qs] Hit xs ys;try discriminate.
  cbn [divergent] in Hit. cbn [app divergent].
  destruct (step_same a b); [now apply IH|reflexivity].
Qed.

Theorem divergent_prefix : forall prefix p q,
  divergent (prefix ++ p) (prefix ++ q) = divergent p q.
Proof.
  induction prefix as [|a rest IH];intros; [reflexivity|].
  cbn [app divergent]. now rewrite (proj2 (step_same_iff a a) eq_refl),IH.
Qed.

Theorem path_write_frame : forall p w v changed, path_set p w v = Some changed ->
  forall q, divergent p q = true -> path_get q changed = path_get q v.
Proof.
  induction p as [|a ps IH]; intros w v changed Run [|b qs] Apart;try discriminate.
  apply path_write_parts in Run as (x & y & Get & SetAt & Write).
  cbn [divergent] in Apart. cbn [path_get].
  destruct (step_same a b) eqn:Test.
  - apply step_same_iff in Test. subst b.
    assert (Nonempty : ps <> []) by (intros Eq;subst ps;discriminate).
    rewrite (written_child _ _ _ _ _ _ _ Nonempty Get SetAt Write),Get.
    exact (IH _ _ _ SetAt _ Apart).
  - assert (Ne : b <> a).
    { intro Eq. subst b. rewrite (proj2 (step_same_iff a a) eq_refl) in Test. discriminate. }
    now rewrite (selector_sibling _ _ _ _ Write _ Ne).
Qed.

Theorem apart_write_frame : forall p w v changed q, apart_paths p q ->
  path_set p w v = Some changed -> path_get q changed = path_get q v.
Proof.
  intros * Apart Run. apply (path_write_frame _ _ _ _ Run). now apply divergent_exact.
Qed.

Theorem different_observation : forall p w v changed q, path_set p w v = Some changed ->
  path_get q changed <> path_get q v -> divergent p q = false.
Proof.
  intros * Run Ne. rewrite <- not_true_iff_false. intro Apart.
  exact (Ne (path_write_frame _ _ _ _ Run _ Apart)).
Qed.

Theorem descendant_observation : forall p w v changed suffix, path_set p w v = Some changed ->
  path_get (p ++ suffix) changed = path_get suffix (path_written p w).
Proof.
  intros * Run. pose proof (path_readback _ _ _ _ Run) as Get. clear Run.
  revert Get. generalize (path_written p w). revert changed.
  induction p as [|a rest IH];intros changed y Hit.
  - injection Hit as <-. reflexivity.
  - cbn [path_get] in Hit. cbn [app path_get].
    destruct (step_get a changed) as [child|] eqn:Step; [|discriminate].
    exact (IH _ _ Hit).
Qed.
