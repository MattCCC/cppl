(* Semantic contracts for the verification pipeline, not a second certificate
   checker or an alternative VIR. Instantiate with the actual production
   source/AST/VIR/obligation types and independently justified observations.
   All program keys here are full semantic subjects, not unchecked digests. *)
From Stdlib Require Import List Bool Arith.
From CppL Require Import RefinementTrace.
Import ListNotations.
Import TraceRefinement.
Module PipelineRefinement.
Section Protocol.
Context {Subject Obligation Certificate Artifact Event : Type}.
Variable required : Subject -> Obligation -> Prop.
Variable valid : Subject -> Obligation -> Prop.
Variable law : Subject -> Prop.
Variable generated : Event -> Subject -> list Obligation -> Prop.
Variable checked : Event -> Subject -> Obligation -> Certificate -> Prop.
Variable reported : Event -> Subject -> Prop.
Variable erased : Event -> Subject -> Artifact -> Prop.

(* Coverage is judged against independently specified required obligations;
   a producer cannot decide that its own list is complete by definition. *)
Definition covers p obs := forall ob, required p ob -> In ob obs.
Definition generation_contract e := forall p obs, generated e p obs -> covers p obs.
Definition checker_contract e := forall p ob cert, checked e p ob cert -> valid p ob.
Definition checked_in p ob es := exists e cert, In e es /\ checked e p ob cert.
Definition report_ready p es :=
  exists before g after obs, es = before ++ g :: after /\ generated g p obs /\
    forall ob, In ob obs -> checked_in p ob after.
Definition erase_ready p es := exists e, In e es /\ reported e p.

(* The report transition must consume evidence previously checked for the
   exact same program and obligation. The erasure transition must follow a
   report for that same program. Nothing is said about producer success. *)
Definition event_contract es e :=
  generation_contract e /\ checker_contract e /\
  (forall p, reported e p -> report_ready p es) /\
  (forall p artifact, erased e p artifact -> erase_ready p es).
Inductive audited : list Event -> Prop :=
| audit_empty : audited []
| audit_snoc : forall es e, audited es -> event_contract es e -> audited (es ++ [e]).

Lemma audited_generation : forall es, audited es -> forall e, In e es -> generation_contract e.
Proof.
  intros es A. induction A as [|es e A IH [G Rest]]; intros x J.
  - contradiction.
  - apply in_app_or in J as [J|J]; [now apply IH|].
    simpl in J. destruct J as [<-|[]]. exact G.
Qed.
Lemma audited_checker : forall es, audited es -> forall e, In e es -> checker_contract e.
Proof.
  intros es A. induction A as [|es e A IH [G [K Rest]]]; intros x J.
  - contradiction.
  - apply in_app_or in J as [J|J]; [now apply IH|].
    simpl in J. destruct J as [<-|[]]. exact K.
Qed.
Lemma checked_after_valid : forall es before g after p ob,
  audited es -> es = before ++ g :: after -> checked_in p ob after -> valid p ob.
Proof.
  intros es before g after p ob A Eq [e [cert [InE C]]].
  assert (J : In e es). { rewrite Eq. apply in_or_app. right. simpl. auto. }
  exact (audited_checker es A e J p ob cert C).
Qed.
Theorem ready_obligations_valid : forall es p, audited es -> report_ready p es ->
  forall ob, required p ob -> valid p ob.
Proof.
  intros es p A [before [g [after [obs [Eq [G All]]]]]] ob Req.
  assert (J : In g es). { rewrite Eq. apply in_or_app. right. simpl. auto. }
  pose proof (audited_generation es A g J p obs G ob Req) as Listed.
  eapply checked_after_valid; [exact A|exact Eq|apply All; exact Listed].
Qed.
Hypothesis obligation_adequacy : forall p, (forall ob, required p ob -> valid p ob) -> law p.
Theorem report_sound : forall es, audited es -> forall e p, In e es -> reported e p -> law p.
Proof.
  intros es A. induction A as [|es e A IH [G [K [R E]]]]; intros x p J P.
  - contradiction.
  - apply in_app_or in J as [J|J]; [eapply IH; eauto|].
    simpl in J. destruct J as [<-|[]]. apply obligation_adequacy.
    eapply ready_obligations_valid; [exact A|now apply R].
Qed.
Theorem erased_reported_sound : forall es, audited es -> forall e p a,
  In e es -> erased e p a -> law p.
Proof.
  intros es A. induction A as [|es e A IH [G [K [R E]]]]; intros x p a J X.
  - contradiction.
  - apply in_app_or in J as [J|J]; [eapply IH; eauto|].
    simpl in J. destruct J as [<-|[]]. destruct (E p a X) as [r [InR R0]].
    eapply report_sound; eauto.
Qed.

(* Extend a history with a sequence of real events. This permits multiple
   events per implementation step without checking reports retroactively. *)
Inductive audit_suffix : list Event -> list Event -> Prop :=
| suffix_empty : forall es, audit_suffix es []
| suffix_cons : forall es e rest, event_contract es e ->
    audit_suffix (es ++ [e]) rest -> audit_suffix es (e::rest).
Theorem audit_append : forall es suffix, audit_suffix es suffix -> audited es -> audited (es ++ suffix).
Proof.
  intros es suffix H. induction H as [es|es e rest E S IH]; intro A.
  - now rewrite app_nil_r.
  - change (audited (es ++ [e] ++ rest)). rewrite app_assoc.
    apply IH. constructor; assumption.
Qed.

(* Connect the event protocol to an independently defined actual execution.
   The transition-to-event proof must account for hidden check/report paths,
   exceptional execution, early returns, caching and cross-module metadata.
   A log emitted by the implementation is not itself this proof. *)
Context {S Input Obs : Type}.
Variable step : transition S Event.
Variable init : Input -> S -> Prop.
Variable final : S -> Obs -> Prop.
Variable history : S -> list Event.
Variable invariant : S -> Prop.
Hypothesis starts : forall i s, init i s -> invariant s /\ history s = [].
Hypothesis transitions : forall s ev t, invariant s -> step s ev t ->
  invariant t /\ history t = history s ++ ev /\ audit_suffix (history s) ev.
Theorem execution_audited : forall i ev o, executes step init final i ev o ->
  exists s, final s o /\ audited (history s).
Proof.
  intros i ev o [s [t [Init [Run Last]]]].
  assert (Stable : forall x es y, invariant x /\ audited (history x) -> step x es y ->
    invariant y /\ audited (history y)).
  { intros x es y [I A] T. destruct (transitions x es y I T) as [J [Eq Suffix]].
    split; [exact J|rewrite Eq; eapply audit_append; eauto]. }
  assert (Start : invariant s /\ audited (history s)).
  { destruct (starts i s Init) as [I E]. split; [exact I|rewrite E; constructor]. }
  pose proof (trace_invariant step (fun x => invariant x /\ audited (history x)) Stable s ev t Run Start) as [_ A].
  exists t. auto.
Qed.
Theorem actual_proven_sound : forall (proven : Obs -> Subject -> Prop),
  (forall s o p, final s o -> proven o p -> exists e, In e (history s) /\ reported e p) ->
  forall i ev o p, executes step init final i ev o -> proven o p -> law p.
Proof.
  intros Proven P i ev o p Run Yes. destruct (execution_audited i ev o Run) as [s [F A]].
  destruct (P s o p F Yes) as [e [J E]]. eapply report_sound; eauto.
Qed.
End Protocol.

(* Erasure and ABI are orthogonal. Even identical ABI representations do not
   prove preservation of source observations; both must be justified. *)
Section Erasure.
Context {Source Erased Machine Event Obs ABI : Type}.
Variable source_behavior : Source -> list Event -> Obs -> Prop.
Variable erased_behavior : Erased -> list Event -> Obs -> Prop.
Variable machine_behavior : Machine -> list Event -> Obs -> Prop.
Variable erases : Source -> Erased -> Prop.
Variable compiles : Erased -> Machine -> Prop.
Variable source_abi : Source -> ABI.
Variable erased_abi : Erased -> ABI.
Variable machine_abi : Machine -> ABI.
Definition erasure_sound := forall p q ev o, erases p q -> erased_behavior q ev o -> source_behavior p ev o.
Definition erasure_complete := forall p q ev o, erases p q -> source_behavior p ev o -> erased_behavior q ev o.
Definition erasure_abi_preserved := forall p q, erases p q -> source_abi p = erased_abi q.
Definition backend_sound := forall q m ev o, compiles q m -> machine_behavior m ev o -> erased_behavior q ev o.
Definition backend_abi_preserved := forall q m, compiles q m -> erased_abi q = machine_abi m.
Theorem erasure_behavior_exact : erasure_sound -> erasure_complete ->
  forall p q ev o, erases p q -> (erased_behavior q ev o <-> source_behavior p ev o).
Proof. intros S C p q ev o E. split; intro H; [eapply S|eapply C]; eauto. Qed.
Theorem conditional_machine_sound : erasure_sound -> backend_sound ->
  forall p q m ev o, erases p q -> compiles q m -> machine_behavior m ev o -> source_behavior p ev o.
Proof. intros S B p q m ev o E C H. eapply S; [exact E|eapply B; eauto]. Qed.
Theorem conditional_machine_abi : erasure_abi_preserved -> backend_abi_preserved ->
  forall p q m, erases p q -> compiles q m -> source_abi p = machine_abi m.
Proof. intros E B p q m H K. transitivity (erased_abi q); [now apply E|now apply B]. Qed.
End Erasure.
End PipelineRefinement.
