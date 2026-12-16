(* Bind replay to independently lowered scalar obligations. The theorem below
   is about the captured restricted program, not arbitrary C++ executions.
   No successful verdict is inferred from capture, shape or metadata alone. *)
From Stdlib Require Import List String Bool Arith ZArith Lia.
From CppL Require Import Syntax Semantics Linear Checker Certificate EvidenceReplay ReplayInventory ReplayExecution
  RefinementWire RefinementWireEquality CompilationKernelDecode CompilationReplay CompilationVirScalar
  CompilationAstVir CompilationScalarConditions CompilationAbiTrust NativeArithmeticExecution.
Import ListNotations RefinementWire ArithmeticExecution.
Local Open Scope string_scope.
Local Open Scope list_scope.
Module CompilationPublication.
Import CompilationScalarConditions CompilationVirScalar.
Definition claim_eqb (name : string) (P : prop) (c : inventory_claim) :=
  match c with InventoryClaim id [] Q false => String.eqb name id && prop_eqb P Q | _ => false end.
Lemma claim_eqb_sound : forall name P c,
  claim_eqb name P c = true -> c = InventoryClaim name [] P false.
Proof.
  intros name P [id ps Q trusted] E. destruct ps; destruct trusted; simpl in E; try discriminate.
  apply andb_true_iff in E as [N Q']. apply String.eqb_eq in N. apply prop_eqb_eq in Q'. now subst.
Qed.
Definition bind_unconditional_claim expected name P :=
  match CompilationReplay.select (claim_eqb name P) (inventory_of_document expected) with Some _ => true | None => false end.
Theorem bind_claim_exact : forall expected name P,
  bind_unconditional_claim expected name P = true -> exists i,
  nth_error (inventory_of_document expected) i = Some (InventoryClaim name [] P false).
Proof.
  intros expected name P E. unfold bind_unconditional_claim in E.
  destruct (CompilationReplay.select _ _) as [c|] eqn:C; [|discriminate].
  apply CompilationReplay.select_sound in C as [I M]. apply claim_eqb_sound in M. subst c.
  now apply In_nth_error in I.
Qed.
Theorem captured_unconditional : forall fuel snapshot results expected k c ds os C (M : model C) name P,
  CompilationReplay.reconstruct fuel snapshot = Some (expected,ReplayDocument k c ds os) ->
  CompilationReplay.check fuel snapshot = Some results -> replay_execution_prepare k c ds = Some C ->
  bind_unconditional_claim expected name P = true -> holds (m_carrier C M) (m_interp C M) [] P.
Proof.
  intros fuel snapshot results expected k c ds os C M name P R Check Prepare B.
  apply bind_claim_exact in B as [i At]. eapply CompilationReplay.captured_claim_valid;
    [exact R|exact Check|exact Prepare|exact At|constructor].
Qed.
Section Instantiation.
Context (Abs : Type) (I : interp Abs).
Lemma argument_domain : forall t v,
  argument_valid t v = true -> dom Abs I (core_type t) (@VZ Abs (integer v)).
Proof.
  intros t v E. unfold argument_valid in E. destruct (as_type t v) eqn:T; [|discriminate].
  unfold as_type in T. destruct (same_type t (value_type v) && fits t (integer v)) eqn:B; [|discriminate].
  apply andb_true_iff in B as [_ F]. simpl. exists (integer v). split; [reflexivity|now apply value_range].
Qed.
(* Argument positions in the scalar expression are newest first in the
   core environment. Closing by fold_left therefore binds the tail outside
   the head. This lemma explicitly verifies that order. *)
Theorem closed_condition_instantiates : forall ts xs P rho,
  args_valid ts xs = true -> holds Abs I rho (close ts P) ->
  holds Abs I (rho_of Abs xs ++ rho) P.
Proof.
  intros ts. induction ts as [|t ts IH]; intros [|v xs] P rho A H; simpl in A; try discriminate.
  - exact H.
  - apply andb_true_iff in A as [V Rest].
    change (holds Abs I rho (close ts (PAll (core_type t) P))) in H.
    specialize (IH xs (PAll (core_type t) P) rho Rest H). simpl in IH.
    specialize (IH (@VZ Abs (integer v)) (argument_domain t v V)).
    exact IH.
Qed.
Corollary closed_condition_at_arguments : forall ts xs s,
  args_valid ts xs = true -> holds Abs I [] (close ts (conditions s)) -> obligation_holds Abs I xs s.
Proof.
  intros. unfold obligation_holds. pose proof (closed_condition_instantiates ts xs (conditions s) [] H H0) as E.
  now rewrite app_nil_r in E.
Qed.
Theorem closed_post_at_arguments : forall ts xs s post,
  args_valid ts xs = true -> holds Abs I [] (close ts (PAnd (conditions s) (post (symbol_value s)))) ->
  obligation_holds Abs I xs s /\ holds Abs I (rho_of Abs xs) (post (symbol_value s)).
Proof.
  intros. pose proof (closed_condition_instantiates ts xs _ [] H H0) as E.
  rewrite app_nil_r in E. exact E.
Qed.
End Instantiation.
Section ScalarPublication.
Context (C : context) (M : model C).
Local Abbreviation Carrier := (m_carrier C M).
Local Abbreviation Model := (m_interp C M).
Theorem published_expression_defined : forall fuel snapshot results expected k c ds os name body args s,
  CompilationReplay.reconstruct fuel snapshot = Some (expected,ReplayDocument k c ds os) ->
  CompilationReplay.check fuel snapshot = Some results -> replay_execution_prepare k c ds = Some C ->
  symbolize (argument_types body) (body_expr body) = Some s ->
  bind_unconditional_claim expected name (close (argument_types body) (conditions s)) = true ->
  args_valid (argument_types body) args = true ->
  semantic_derivation Carrier Model (argument_types body) args (body_expr body) s ->
  exists v, evaluate (env_of args) (body_expr body) = Some v /\ evaluation_matches Carrier Model args s v.
Proof.
  intros fuel snapshot results expected k c ds os name body args s R Check Prepare Sym B A D.
  assert (H : holds Carrier Model [] (close (argument_types body) (conditions s))).
  { eapply captured_unconditional; eauto. }
  pose proof (closed_condition_at_arguments Carrier Model _ _ _ A H) as Cond.
  eapply semantic_derivation_sound in D. exact (D A Cond).
Qed.
Theorem published_scalar_postcondition : forall fuel snapshot results expected k c ds os name body args s post,
  CompilationReplay.reconstruct fuel snapshot = Some (expected,ReplayDocument k c ds os) ->
  CompilationReplay.check fuel snapshot = Some results -> replay_execution_prepare k c ds = Some C ->
  symbolize (argument_types body) (body_expr body) = Some s ->
  bind_unconditional_claim expected name (close (argument_types body) (PAnd (conditions s) (post (symbol_value s)))) = true ->
  args_valid (argument_types body) args = true ->
  semantic_derivation Carrier Model (argument_types body) args (body_expr body) s ->
  exists v, evaluate (env_of args) (body_expr body) = Some v /\ evaluation_matches Carrier Model args s v /\
  holds Carrier Model (rho_of Carrier args) (post (symbol_value s)).
Proof.
  intros fuel snapshot results expected k c ds os name body args s post R Check Prepare Sym B A D.
  assert (H : holds Carrier Model [] (close (argument_types body) (PAnd (conditions s) (post (symbol_value s))))) by
    (eapply captured_unconditional; eauto).
  destruct (closed_post_at_arguments Carrier Model _ _ _ _ A H) as [Cond Post].
  apply semantic_derivation_sound in D. destruct (D A Cond) as [v [E V]]. eauto.
Qed.
Theorem published_ast_vir_expression : forall callees fuel snapshot results expected k c ds os name ast vir body args s,
  CompilationReplay.reconstruct fuel snapshot = Some (expected,ReplayDocument k c ds os) ->
  CompilationReplay.check fuel snapshot = Some results -> replay_execution_prepare k c ds = Some C ->
  CompilationAstVir.validate_bodies callees fuel ast vir = Some body ->
  symbolize (argument_types body) (body_expr body) = Some s ->
  bind_unconditional_claim expected name (close (argument_types body) (conditions s)) = true ->
  args_valid (argument_types body) args = true -> symbol_type s = result_type body ->
  semantic_derivation Carrier Model (argument_types body) args (body_expr body) s ->
  exists v, CompilationAstVir.eval_ast_function callees fuel ast args = Some v /\
    CompilationAstVir.eval_vir_function callees fuel vir args = Some v /\ evaluation_matches Carrier Model args s v.
Proof.
  intros callees fuel snapshot results expected k c ds os name ast vir body args s R Check Prepare Match Sym B A T D.
  destruct (published_expression_defined fuel snapshot results expected k c ds os name body args s R Check Prepare Sym B A D) as [v [E V]].
  pose proof V as [VT [VF _]]. assert (S : select_type (result_type body) v = Some v).
  { unfold select_type,as_type. rewrite <- T, <- VT, (proj2 (same_type_exact _ _) eq_refl), VF. reflexivity. }
  assert (Invoke : invoke body args = Some v) by (unfold invoke; rewrite A,E; exact S).
  apply CompilationAstVir.validate_bodies_exact in Match as [Ast Vir].
  exists v. unfold CompilationAstVir.eval_ast_function,CompilationAstVir.eval_vir_function,RefinementWire.bind.
  rewrite Ast,Vir. auto.
Qed.
End ScalarPublication.
End CompilationPublication.
