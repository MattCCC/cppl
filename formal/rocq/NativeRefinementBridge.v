(* Connect the universal infrastructure to the current native model without
   copying the checker, the source grammar, the memory model or the calculus.
   The final actual-C++ refinement is deliberately a separate proof input. *)
From Stdlib Require Import List ZArith Bool Arith.
From CppL Require Import Syntax Semantics Checker Certificate Linear KernelFuel
  NativeExecution NativeBudget NativeConfiguredCheck NativeAcceptance
  NativePublicSource NativeRecursiveValue NativeRecursiveLifetime NativeLayoutInjectivity
  NativeStatementSimulation NativeStatementExecution NativeMemoryAccess.
From CppL Require Import RefinementTrace RefinementComputation.
Import ListNotations.
Import TraceRefinement.
Module NativeBridgeRefinement.

(* The adapter embeds an existing evaluator into the labelled trace machinery.
   It introduces no other way of finishing and no acceptance predicate.
   Its adequacy is proved in both directions. The adapter is NOT C++ execution. *)
Section Evaluator.
Context {Input Result E : Type}.
Variable eval : Input -> Result.
Variable observations : Input -> list E.
Inductive evaluation_state := Start : Input -> evaluation_state
                           | Finish : Input -> Result -> evaluation_state.
Inductive eval_step : transition evaluation_state E :=
| eval_once : forall i, eval_step (Start i) (observations i) (Finish i (eval i)).
Definition eval_init i s := s = Start i.
Definition eval_final s r := exists i, s = Finish i r.
Definition eval_invariant i s := s = Start i \/ s = Finish i (eval i).
Lemma eval_step_preserves : forall i s ev t, eval_invariant i s -> eval_step s ev t -> eval_invariant i t.
Proof. intros i s ev t [Eq|Eq] H; subst s; inversion H; subst; [right; reflexivity]. Qed.
Theorem evaluation_exact : forall i ev r,
  executes eval_step eval_init eval_final i ev r -> r = eval i.
Proof.
  intros i ev r [s [t [Init [Run [j Last]]]]].
  assert (I : eval_invariant i s) by (left; exact Init).
  pose proof (trace_invariant eval_step (eval_invariant i) (eval_step_preserves i) s ev t Run I) as [A|A];
    rewrite Last in A; [discriminate|now inversion A].
Qed.
Lemma finished_trace_empty : forall i r ev t,
  trace eval_step (Finish i r) ev t -> ev = [].
Proof.
  intros i r ev t H. inversion H; subst; [reflexivity|].
  match goal with K : eval_step (Finish _ _) _ _ |- _ => inversion K end.
Qed.
Theorem evaluation_observations_exact : forall i ev r,
  executes eval_step eval_init eval_final i ev r -> ev = observations i.
Proof.
  intros i ev r [s [t [Init [Run [j Last]]]]]. unfold eval_init in Init. subst s t.
  inversion Run as [s|s u t a b Step Rest]; subst; try discriminate.
  inversion Step; subst.
  match goal with K : trace eval_step (Finish _ _) ?es _ |- _ =>
    pose proof (finished_trace_empty _ _ _ _ K) as Empty; rewrite Empty; apply app_nil_r end.
Qed.
Theorem evaluation_exists : forall i, executes eval_step eval_init eval_final i (observations i) (eval i).
Proof.
  intro i. exists (Start i), (Finish i (eval i)). split; [reflexivity|].
  split; [apply trace_one; constructor|exists i; reflexivity].
Qed.
End Evaluator.

(* Instantiation of the reusable adapter with the existing configured public
   source semantics. Actual native execution is a separately supplied
   transition relation. Neither its transition nor its final observation is
   defined here by reference to the Rocq checking result. *)
Section PublicKernel.
Context {Native Event : Type}.
Variable native_step : transition Native Event.
Variable native_init : unit -> Native -> Prop.
Variable native_final : Native -> public_source_result -> Prop.

Theorem native_acceptance_refines_from_simulation : forall src C L system_allowed policy budget h goal evidence P e
    (obs : unit -> list Event),
  execution_refinement native_step
    (eval_step (fun _ : unit => execute_public_source src C L system_allowed policy budget h goal evidence P e) obs)
    native_init eval_init native_final eval_final ->
  (0 <= configured_steps L <= uint64_max)%Z -> recursive_heap_wf h ->
  forall ev after copy,
    executes native_step native_init native_final tt ev (PublicExecuted (Some (Returned after (Some copy)))) ->
    kernel_check_at_normal C (S (configured_depth L)) (configured_linear_fuel L) check_certificate P e = true /\
    recursive_heap_wf after /\ read_live_tree after copy = Some (prop_layout P) /\
    read_live_tree after goal = Some (prop_layout P) /\ read_live_tree after evidence = Some (evid_layout e) /\
    trees_disjoint goal copy /\ trees_disjoint evidence copy.
Proof.
  intros src C L allowed policy budget h goal evidence P e obs R B W ev after copy Run.
  pose proof (refine_execution _ _ _ _ _ _ R tt ev _ Run) as Exec.
  apply evaluation_exact in Exec. symmetry in Exec.
  eapply public_source_acceptance_refines; [exact B|exact W|exact Exec].
Qed.
Theorem native_acceptance_sound_from_simulation : forall src (C : context) (M : model C) L system_allowed policy budget h goal evidence P e
    (obs : unit -> list Event),
  execution_refinement native_step
    (eval_step (fun _ : unit => execute_public_source src C L system_allowed policy budget h goal evidence P e) obs)
    native_init eval_init native_final eval_final ->
  (0 <= configured_steps L <= uint64_max)%Z -> recursive_heap_wf h ->
  forall ev after copy accepted,
    executes native_step native_init native_final tt ev (PublicExecuted (Some (Returned after (Some copy)))) ->
    read_live_tree after copy = Some (prop_layout accepted) ->
    accepted = P /\ holds (m_carrier C M) (m_interp C M) [] accepted.
Proof.
  intros src C M L allowed policy budget h goal evidence P e obs R B W ev after copy accepted Run Read.
  pose proof (refine_execution _ _ _ _ _ _ R tt ev _ Run) as Exec.
  apply evaluation_exact in Exec. symmetry in Exec.
  eapply public_source_acceptance_sound; [exact B|exact W|exact Exec|exact Read].
Qed.
End PublicKernel.

(* Native statement machine: deterministic native reaches is lifted to the
   generic relation. Leaves still use NativeExecution and existing concrete
   memory/arithmetic models; no alternate statement AST is introduced. *)
Section StatementBridge.
Context {S A Op Test Expr Event : Type}.
Variable action : Op -> computation S unit.
Variable test : Test -> computation S bool.
Variable expr : Expr -> computation S A.
Definition statement_step : transition (configuration S A Op Test Expr) Event :=
  silent_step (machine_step action test expr).
Theorem statement_trace_exact : forall c ev d,
  trace statement_step c ev d <-> ev = [] /\ reaches (machine_step action test expr) c d.
Proof.
  intros c ev d. split.
  - apply trace_native_reaches.
  - intros [-> R]. apply native_reaches_trace. exact R.
Qed.
End StatementBridge.

(* A concrete reusable memory contract, discharged using the existing complete
   object access model. Arbitrary references, subobject lifetime and physical
   address correspondence remain integration obligations, not inferred here. *)
Theorem complete_read_preserves_heap {A} (s t : laid_memory A) p access x :
  laid_wf s -> laid_read p access s = Returned t x -> laid_wf t.
Proof. intros W E. apply laid_read_exact in E as [-> _]. exact W. Qed.
Theorem complete_write_then_read_preserves_heap {A} (s t u : laid_memory A) p access x y :
  laid_wf s -> laid_store p access x s = Returned t tt ->
  laid_read p access t = Returned u y -> laid_wf u.
Proof. intros W E F. eapply complete_read_preserves_heap; [eapply laid_store_wf; eauto|exact F]. Qed.
End NativeBridgeRefinement.
