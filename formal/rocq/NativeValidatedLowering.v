(* Finite, executable leaf catalogue. A mapping is admitted only after the
   validator identifies the exact source and target operation and a local
   semantic proof has been established. The catalogue does not grant validity
   to any C++ cursor by itself. *)
From Stdlib Require Import List Bool Arith.
From CppL Require Import NativeExecution NativeStatementExecution NativeStatementSimulation.
From CppL Require Import NativeStatementLowering NativeLeafCoverage.
Import ListNotations.
Module ValidatedLoweringRefinement.
Section Catalog.
Context {K V : Type}.
Variable equal : K -> K -> bool.
Hypothesis equal_exact : forall a b, equal a b = true <-> a = b.
Fixpoint lookup (key : K) (entries : list (K * V)) : option V :=
  match entries with
  | [] => None
  | (k,v)::rest => if equal key k then Some v else lookup key rest
  end.
Fixpoint unique (entries : list (K * V)) : bool :=
  match entries with
  | [] => true
  | (k,_)::rest => negb (existsb (fun p => equal k (fst p)) rest) && unique rest
  end.
Lemma lookup_member : forall entries k v, lookup k entries = Some v -> In (k,v) entries.
Proof.
  induction entries as [|[key val] rest IH]; intros k v H; simpl in H; [discriminate|].
  destruct (equal k key) eqn:E.
  - apply equal_exact in E. inversion H; subst. left. reflexivity.
  - right. eapply IH; exact H.
Qed.
Lemma unique_lookup : forall entries k v,
  unique entries = true -> In (k,v) entries -> lookup k entries = Some v.
Proof.
  induction entries as [|[key val] rest IH]; intros k v U I; [contradiction|].
  cbn [unique] in U. apply andb_true_iff in U as [N U].
  apply negb_true_iff in N. destruct I as [E|I].
  - injection E as EqK EqV. subst key val. simpl. rewrite (proj2 (equal_exact k k) eq_refl). reflexivity.
  - simpl. destruct (equal k key) eqn:E.
    + apply equal_exact in E. subst key.
      assert (B : existsb (fun p => equal k (fst p)) rest = true).
      { apply existsb_exists. exists (k,v). split; [exact I|apply equal_exact; reflexivity]. }
      congruence.
    + now apply IH.
Qed.
Variable check : K -> V -> bool.
Definition validated (entries : list (K * V)) :=
  unique entries && forallb (fun p => check (fst p) (snd p)) entries.
Definition admitted (entries : list (K * V)) k :=
  match lookup k entries with Some _ => true | None => false end.
Definition resolve (default : V) entries k :=
  match lookup k entries with Some v => v | None => default end.
Theorem admitted_checked : forall entries k default,
  validated entries = true -> admitted entries k = true ->
  check k (resolve default entries k) = true.
Proof.
  intros entries k default H A. unfold validated in H.
  apply andb_true_iff in H as [_ Checks]. unfold admitted, resolve in *.
  destruct (lookup k entries) as [v|] eqn:E; [|discriminate].
  apply lookup_member in E. rewrite forallb_forall in Checks. exact (Checks (k,v) E).
Qed.
Theorem missing_mapping_refused : forall entries k,
  lookup k entries = None -> admitted entries k = false.
Proof. intros entries k N. unfold admitted. now rewrite N. Qed.
End Catalog.

(* The checked domains are finite and determined before execution. The target
   leaf renaming may be arbitrary outside those domains: the syntax and
   continuation coverage theorem proves no such leaf executes in a run. *)
Section Program.
Context {S A O T X O' T' X' : Type}.
Variables (op : O -> O') (test : T -> T') (expr : X -> X').
Variables (okO : O -> bool) (okT : T -> bool) (okX : X -> bool).
Variables (source_action : O -> computation S unit) (source_test : T -> computation S bool)
  (source_expr : X -> computation S A).
Variables (target_action : O' -> computation S unit) (target_test : T' -> computation S bool)
  (target_expr : X' -> computation S A).
Hypothesis op_sound : forall o, okO o = true -> forall s, source_action o s = target_action (op o) s.
Hypothesis test_sound : forall t, okT t = true -> forall s, source_test t s = target_test (test t) s.
Hypothesis expr_sound : forall x, okX x = true -> forall s, source_expr x s = target_expr (expr x) s.
Local Abbreviation covered := (LeafCoverageRefinement.covered okO okT okX).
Local Abbreviation lower := (StatementLoweringRefinement.lower op test expr).
Local Abbreviation source := (machine_step source_action source_test source_expr).
Local Abbreviation target := (machine_step target_action target_test target_expr).
Theorem validated_lowering_terminal : forall p s r,
  covered p = true -> reaches source (Running p s []) (Halted r) ->
  reaches target (Running (lower p) s []) (Halted r).
Proof.
  intros p s r C R. apply StatementLoweringRefinement.lowering_terminal.
  eapply LeafCoverageRefinement.checked_leaves_terminal; eauto.
Qed.
Theorem validated_lowering_no_ub : forall p s,
  covered p = true -> ~ reaches target (Running (lower p) s []) (Halted Undefined) ->
  ~ reaches source (Running p s []) (Halted Undefined).
Proof. intros p s C Safe Run. apply Safe. eapply validated_lowering_terminal; eauto. Qed.
End Program.
End ValidatedLoweringRefinement.
