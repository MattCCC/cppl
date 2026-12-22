(* Reduce all maximal runs to local work at each reachable instruction.
   A rank need not be a fuel, or even a natural number. Its descent is
   required on exceptional edges and cleanup just as on normal edges. *)
From Stdlib Require Import List Wellfounded.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeUnrTarget.
Import ListNotations.
Local Open Scope list_scope.

Section Progress.
Variable H : semantics.
Implicit Types s t : configuration H.

(* A postcondition on boundary observations, separate from the machine. *)
Variable finish : list event -> outcome state rv -> Prop.
Variable inv : list event -> configuration H -> Prop.
Variable W : Type.
Variable smaller : W -> W -> Prop.
Variable rank : list event -> configuration H -> W.

Definition local_steps :=
  forall es s, inv es s ->
  match observe_exit H s with
  | Some o => (forall u, ~ successor H u s) /\ finish es o
  | None =>
      (exists t, successor H t s) /\
      forall e t, transition H s e t ->
        defined e /\ inv (es ++ [e]) t /\ smaller (rank (es ++ [e]) t) (rank es s)
  end.

Lemma descent : well_founded smaller -> local_steps ->
  forall s es, inv es s -> Acc (successor H) s.
Proof.
  intros WF Step s es I. remember (rank es s) as w eqn:E.
  revert s es I E. induction w using (well_founded_induction_type WF).
  intros s es I E. constructor. intros t Edge.
  specialize (Step es s I). destruct (observe_exit H s).
  - exfalso. exact (proj1 Step t Edge).
  - destruct Edge as [e Move].
    destruct (proj2 Step e t Move) as [_ [Next Drop]].
    subst w. eauto.
Qed.

Lemma preserve : local_steps ->
  forall s es t, path H s es t -> forall prefix, inv prefix s ->
    Forall defined es /\ inv (prefix ++ es) t.
Proof.
  intros Step s es t Walk. induction Walk as [s|s t u e es Move Tail IH]; intros pre I.
  - rewrite app_nil_r. now split; [constructor|].
  - specialize (Step pre s I). destruct (observe_exit H s).
    + exfalso. apply (proj1 Step t). now exists e.
    + destruct (proj2 Step e t Move) as [Safe [Next _]].
      destruct (IH _ Next) as [Rest Last]. rewrite <- app_assoc in Last.
      split; [now constructor|exact Last].
Qed.

Theorem run_to_boundary : well_founded smaller -> local_steps ->
  forall i s, inv [] s -> (forall es o, finish es o -> post i es o) ->
    completes H i s.
Proof.
  intros WF Step i s Begin Exit. split; [exact (descent WF Step s [] Begin)|].
  intros es t Walk. destruct (preserve Step _ _ _ Walk [] Begin) as [Safe Last].
  split; [exact Safe|]. specialize (Step es t Last). destruct (observe_exit H t).
  - exact (conj (proj1 Step) (Exit _ _ (proj2 Step))).
  - exact (proj1 Step).
Qed.
End Progress.

(* There is an actual finite return or unwind. This also applies after
   any permitted prefix, without determinism or a choice axiom. *)
Theorem continuation_exists : forall H i s, completes H i s ->
  forall es t, path H s es t ->
    exists rest u o, path H t rest u /\ observe_exit H u = Some o /\ post i (es ++ rest) o.
Proof.
  intros H i s [Well Paths] es t Walk.
  assert (AccT : Acc (successor H) t).
  { clear Paths. induction Walk; [exact Well|].
    apply IHWalk. eapply Acc_inv; [exact Well|]. now exists e. }
  revert es Walk. induction AccT as [t _ IH]. intros es Walk.
  pose proof (proj2 (Paths es t Walk)) as Now. destruct (observe_exit H t) as [o|] eqn:Stop.
  - exists [],t,o. rewrite app_nil_r. split;[constructor|]. exact (conj Stop (proj2 Now)).
  - destruct Now as [u [e Move]].
    assert (Next : path H s (es ++ [e]) u).
    { clear IH Paths Well. induction Walk.
      - econstructor; [exact Move|constructor].
      - cbn. econstructor; eauto. }
    destruct (IH u (ex_intro _ e Move) _ Next) as (rest & last & o & Tail & End & Good).
    exists (e :: rest),last,o. split;[econstructor; eauto|].
    rewrite <- app_assoc in Good. exact (conj End Good).
Qed.

Theorem any_fault_blocks : forall H i s es t op u,
  path H s es t -> transition H t (Fault op) u -> ~ completes H i s.
Proof.
  intros H i s es t op u Walk Move [_ All].
  assert (Bad : path H s (es ++ [Fault op]) u).
  { clear All. induction Walk; cbn; econstructor; eauto using Here. }
  pose proof (proj1 (All _ _ Bad)) as Safe.
  apply Forall_app in Safe. exact (Forall_inv (proj2 Safe)).
Qed.
