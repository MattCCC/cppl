(* Call-graph closure and well-founded assume/guarantee reasoning. The graph
   is a certificate about actual resolved targets, not a substitute for the
   semantic extraction proof. Dynamic dispatch must include every target. *)
From Stdlib Require Import List Bool Arith Lia Wellfounded.
From CppL Require Import RefinementTrace.
Import ListNotations.
Module ModulesRefinement.
Section Graph.
Context {F : Type}.
Variable eqb : F -> F -> bool.
Hypothesis eqb_exact : forall x y, eqb x y = true <-> x = y.
Definition member (f : F) (fs : list F) := existsb (eqb f) fs.
Lemma member_exact : forall f fs, member f fs = true <-> In f fs.
Proof.
  intros f fs. unfold member. rewrite existsb_exists. split.
  - intros [g [G E]]. apply eqb_exact in E. now subst g.
  - intro H. exists f. split; [exact H|apply eqb_exact; reflexivity].
Qed.
Variable targets : F -> list F.
Definition closedb (domain : list F) :=
  forallb (fun f => forallb (fun g => member g domain) (targets f)) domain.
Definition closed (domain : list F) :=
  forall f g, In f domain -> In g (targets f) -> In g domain.
Theorem closedb_exact : forall domain, closedb domain = true <-> closed domain.
Proof.
  intro domain. unfold closedb, closed. rewrite forallb_forall. split.
  - intros H f g F0 G0. specialize (H f F0). rewrite forallb_forall in H.
    apply member_exact. now apply H.
  - intros H f F0. apply forallb_forall. intros g G0. apply member_exact. eauto.
Qed.
Variable actual_call : F -> F -> Prop.
Definition covers_calls (domain : list F) :=
  forall f g, In f domain -> actual_call f g -> In g (targets f).
Theorem closed_actual : forall domain, closedb domain = true -> covers_calls domain ->
  forall f g, In f domain -> actual_call f g -> In g domain.
Proof. intros domain C H f g F0 E. apply closedb_exact in C. eapply C; [exact F0|eapply H; eauto]. Qed.
Inductive call_chain : F -> F -> Prop :=
| chain_empty : forall f, call_chain f f
| chain_step : forall f g h, actual_call f g -> call_chain g h -> call_chain f h.
Theorem reachable_closed : forall domain, closedb domain = true -> covers_calls domain ->
  forall f g, call_chain f g -> In f domain -> In g domain.
Proof.
  intros domain C H f g R. induction R as [f|f g h E R IH]; intro J; [exact J|].
  apply IH. eapply closed_actual; eauto.
Qed.

(* Separate local proofs for each function. The argument index is arbitrary
   (state, input, frame or other well-founded measure); it is not merely the
   function ID, so mutual recursion is expressible. This is a proof rule for
   terminating contracts, not an assertion that C++ recursion terminates. *)
Context {Input : Type}.
Variable smaller : (F * Input) -> (F * Input) -> Prop.
Variable guarantee : F -> Input -> Prop.
Definition local_recursive_contract (domain : list F) (f : F) :=
  forall x, (forall g y, actual_call f g -> smaller (g,y) (f,x) ->
    In g domain -> guarantee g y) -> guarantee f x.
Theorem recursive_contracts : forall domain,
  well_founded smaller -> closedb domain = true -> covers_calls domain ->
  (forall f, In f domain -> local_recursive_contract domain f) ->
  forall f x, In f domain -> guarantee f x.
Proof.
  intros domain WF C Cov Loc f x.
  assert (All : forall z : F * Input, In (fst z) domain -> guarantee (fst z) (snd z)).
  { apply (well_founded_induction WF (fun z => In (fst z) domain -> guarantee (fst z) (snd z))). intros [g y] IH G. cbn in *.
    apply (Loc g G y). intros h w Edge Less H.
    exact (IH (h,w) Less H). }
  exact (All (f,x)).
Qed.
(* Stronger form: a function body may use a callee contract only after proving
   a decreasing edge. The domain membership is derived from graph closure. *)
Definition body_contract (domain : list F) (f : F) :=
  forall x, (forall g y, actual_call f g -> smaller (g,y) (f,x) ->
    guarantee g y) -> guarantee f x.
Theorem closed_recursive_bodies : forall domain,
  well_founded smaller -> closedb domain = true -> covers_calls domain ->
  (forall f, In f domain -> body_contract domain f) ->
  forall f x, In f domain -> guarantee f x.
Proof.
  intros domain WF C Cov Loc. eapply recursive_contracts; [exact WF|exact C|exact Cov|].
  intros f F0 x IH. apply (Loc f F0 x). intros g y E L.
  apply IH; [exact E|exact L|]. eapply closed_actual; eauto.
Qed.
End Graph.

(* One-way module linking. Export and import relations may include full type,
   ABI, proof context and implementation identities, rather than a name alone. *)
Section Linking.
Context {Key Contract : Type}.
Variable compatible : Contract -> Contract -> Prop.
Definition imports_satisfied (imports exports : list (Key * Contract)) :=
  forall k expected, In (k,expected) imports -> exists provided,
    In (k,provided) exports /\ compatible provided expected.
Variable realizes : Key -> Contract -> Prop.
Hypothesis compatible_sound : forall k p e, compatible p e -> realizes k p -> realizes k e.
Theorem linking_sound : forall imports exports,
  imports_satisfied imports exports ->
  (forall k c, In (k,c) exports -> realizes k c) ->
  forall k c, In (k,c) imports -> realizes k c.
Proof.
  intros I E H P k c C. destruct (H k c C) as [p [D F]]. eapply compatible_sound; eauto.
Qed.
Theorem linking_extension : forall imports exports more,
  imports_satisfied imports exports -> imports_satisfied imports (exports ++ more).
Proof. intros I E M H k c C. destruct (H k c C) as [p [D F]]. exists p. split; [apply in_or_app; auto|exact F]. Qed.
End Linking.
End ModulesRefinement.
