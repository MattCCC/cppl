(* Relation-valued contracts over the existing native outcome algebra.
   No new C++ syntax, memory representation or exception semantics. *)
From Stdlib Require Import List Bool Arith Lia.
From CppL Require Import NativeExecution NativeStatementExecution.
From CppL Require Import RefinementTrace.
Import ListNotations.
Module ComputationRefinement.
Inductive outcome_rel {C A X Y} (R : C -> A -> Prop) (V : X -> Y -> Prop) :
    outcome C X -> outcome A Y -> Prop :=
| rel_return : forall c a x y, R c a -> V x y ->
    outcome_rel R V (Returned c x) (Returned a y)
| rel_raise : forall c a e, R c a -> outcome_rel R V (Raised c e) (Raised a e)
| rel_undefined : outcome_rel R V Undefined Undefined
| rel_terminate : outcome_rel R V Terminated Terminated.
Definition contract {C A X Y} (R : C -> A -> Prop) (V : X -> Y -> Prop)
    (f : computation C X) (g : computation A Y) :=
  forall c a, R c a -> outcome_rel R V (f c) (g a).
Definition defined_outcome {S X} (I : S -> Prop) (r : outcome S X) :=
  @NativeStatementExecution.outcome_safe S X I r.
Definition safe_computation {S X} (I : S -> Prop) (f : computation S X) :=
  @NativeStatementExecution.safe_leaf S X I f.
Lemma relation_mono {C A X Y} (R Q : C -> A -> Prop) (V W : X -> Y -> Prop) :
  (forall c a, R c a -> Q c a) -> (forall x y, V x y -> W x y) ->
  forall x y, outcome_rel R V x y -> outcome_rel Q W x y.
Proof. intros H K x y E; destruct E; constructor; auto. Qed.
Lemma pure_contract {C A X Y} (R : C -> A -> Prop) (V : X -> Y -> Prop) x y :
  V x y -> contract R V (pure x) (pure y).
Proof. intros H c a J. constructor; assumption. Qed.
Theorem bind_contract {C A X Y U W} (R : C -> A -> Prop) (V : X -> Y -> Prop)
    (Q : U -> W -> Prop) (f : computation C X) (g : computation A Y)
    (k : X -> computation C U) (l : Y -> computation A W) :
  contract R V f g -> (forall x y, V x y -> contract R Q (k x) (l y)) ->
  contract R Q (bind f k) (bind g l).
Proof.
  intros F K c a H. specialize (F c a H). unfold bind.
  destruct F; cbn; try (constructor; assumption). eapply K; eauto.
Qed.
Theorem handle_contract {C A X Y} (R : C -> A -> Prop) (V : X -> Y -> Prop)
    (f : computation C X) (g : computation A Y) h k :
  contract R V f g -> (forall e, contract R V (h e) (k e)) ->
  contract R V (handle f h) (handle g k).
Proof.
  intros F H c a J. specialize (F c a J). unfold handle.
  destruct F; try (constructor; assumption). apply H; assumption.
Qed.
Theorem noexcept_contract {C A X Y} (R : C -> A -> Prop) (V : X -> Y -> Prop)
    (f : computation C X) (g : computation A Y) :
  contract R V f g -> contract R V (no_throw f) (no_throw g).
Proof. intros F c a H. specialize (F c a H). unfold no_throw. destruct F; constructor; auto. Qed.
Theorem scoped_contract {C A X Y} (R : C -> A -> Prop) (V : X -> Y -> Prop)
    (f : computation C X) (g : computation A Y) d e :
  contract R V f g -> contract R (@eq unit) d e ->
  contract R V (scoped f d) (scoped g e).
Proof.
  intros F D c a H. specialize (F c a H). unfold scoped.
  destruct F as [c' a' x y J K|c' a' ex J| |].
  - specialize (D c' a' J). destruct D; constructor; auto.
  - specialize (D c' a' J). destruct D; constructor; auto.
  - constructor.
  - constructor.
Qed.
Definition choose {S X} (cond : computation S bool) (yes no : computation S X) :=
  bind cond (fun b => if b then yes else no).
Theorem choose_contract {C A X Y} (R : C -> A -> Prop) (V : X -> Y -> Prop)
    (c : computation C bool) (a : computation A bool) (cy cn : computation C X) (ay an : computation A Y) :
  contract R (@eq bool) c a -> contract R V cy ay -> contract R V cn an ->
  contract R V (choose c cy cn) (choose a ay an).
Proof.
  intros C0 Y0 N0. unfold choose. apply (bind_contract R (@eq bool) V); [exact C0|].
  intros x y <-. destruct x; assumption.
Qed.
Theorem outcome_rel_compose {C A B X Y Z} (R : C -> A -> Prop) (Q : A -> B -> Prop)
    (V : X -> Y -> Prop) (W : Y -> Z -> Prop) c a b :
  outcome_rel R V c a -> outcome_rel Q W a b ->
  outcome_rel (TraceRefinement.relation_compose R Q) (TraceRefinement.relation_compose V W) c b.
Proof.
  intros H K. destruct H; inversion K; subst; constructor; unfold TraceRefinement.relation_compose; eauto.
Qed.
Theorem contract_compose {C A B X Y Z} (R : C -> A -> Prop) (Q : A -> B -> Prop)
    (V : X -> Y -> Prop) (W : Y -> Z -> Prop)
    (f : computation C X) (g : computation A Y) (h : computation B Z) :
  contract R V f g -> contract Q W g h ->
  contract (TraceRefinement.relation_compose R Q) (TraceRefinement.relation_compose V W) f h.
Proof. intros F G c b [a [H K]]. eapply outcome_rel_compose; [apply F; exact H|apply G; exact K]. Qed.
Theorem defined_transfer {C A X Y} (R : C -> A -> Prop) (V : X -> Y -> Prop)
    (I : C -> Prop) (J : A -> Prop) c a :
  (forall c a, R c a -> J a -> I c) -> outcome_rel R V c a ->
  defined_outcome J a -> defined_outcome I c.
Proof. intros H K. destruct K; cbn; eauto. Qed.
Theorem bind_safe {S X Y} (I : S -> Prop) (f : computation S X) (g : X -> computation S Y) :
  safe_computation I f -> (forall x, safe_computation I (g x)) -> safe_computation I (bind f g).
Proof. intros F G s H. specialize (F s H). unfold bind.
  destruct (f s) as [t x|t e| |]; cbn in *; try exact F.
  exact (G x t F). Qed.
Theorem handle_safe {S X} (I : S -> Prop) (f : computation S X) h :
  safe_computation I f -> (forall e, safe_computation I (h e)) -> safe_computation I (handle f h).
Proof. intros F G s H. specialize (F s H). unfold handle.
  destruct (f s) as [t x|t e| |]; cbn in *; try exact F.
  exact (G e t F). Qed.
Theorem scoped_safe {S X} (I : S -> Prop) (f : computation S X) d :
  safe_computation I f -> safe_computation I d -> safe_computation I (scoped f d).
Proof.
  intros F D s H. specialize (F s H). unfold scoped.
  destruct (f s) as [t x|t e| |]; cbn in *.
  - specialize (D t F). destruct (d t); cbn in *; auto.
  - specialize (D t F). destruct (d t); cbn in *; auto.
  - exact F.
  - exact F.
Qed.

(* The existing fuel-free successful loop relation is reused. Failed, throwing
   and diverging executions are not identified with a successful loop. *)
Theorem while_refines {C A} (R : C -> A -> Prop) cc ac cb ab :
  contract R (@eq bool) cc ac -> contract R (@eq unit) cb ab ->
  forall c d, while_returns cc cb c d -> forall a, R c a ->
  exists b, while_returns ac ab a b /\ R d b.
Proof.
  intros HC HB c d H. induction H as [c t C0|c t u v C0 B0 Run IH]; intros a R0.
  - specialize (HC c a R0). rewrite C0 in HC.
    destruct (ac a) as [atgt flag|atgt ex| |] eqn:Test; inversion HC; subst.
    exists atgt. split; [apply WhileStop; exact Test|assumption].
  - specialize (HC c a R0). rewrite C0 in HC.
    destruct (ac a) as [atgt flag|atgt ex| |] eqn:Test; inversion HC; subst.
    assert (Rt : R t atgt) by assumption. specialize (HB t atgt Rt).
    rewrite B0 in HB. destruct (ab atgt) as [btgt []|btgt ex| |] eqn:Body; inversion HB; subst.
    assert (Ru : R u btgt) by assumption. destruct (IH btgt Ru) as [b [L M]].
    exists b. split; [eapply WhileStep; [exact Test|exact Body|exact L]|exact M].
Qed.
End ComputationRefinement.
