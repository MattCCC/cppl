(* Compose an independently established cursor-execution correspondence with
   the mechanically checked statement translation. The source relation is
   supplied separately and never defined in terms of the candidate or checker.
   The extractor's structural success does not discharge source correspondence. *)
From Stdlib Require Import List Bool.
From CppL Require Import NativeExecution NativeStatementExecution NativeStatementSimulation.
From CppL Require Import RefinementTrace NativeClangFragment NativeClangInventory NativeLeafCoverage.
Import ListNotations TraceRefinement ClangFragmentRefinement.
Module ClangValidationRefinement.
Section Bridge.
Context {S A Native Event Input : Type}.
Variables (source_step : transition Native Event) (source_init : Input -> Native -> Prop)
  (source_final : Native -> outcome S (control A) -> Prop).
Variables (initial_state : Input -> S) (nodes : snapshot) (root : nat).
Variables (cursor_action model_action : nat -> computation S unit)
  (cursor_test model_test : nat -> computation S bool)
  (cursor_expr model_expr : nat -> computation S A).
Variables (action_checked test_checked expr_checked : nat -> bool).
(* Checking an opaque expression requires a proof of its full behavior,
   including state changes, errors, exceptional exits and UB. *)
Hypothesis action_sound : forall id, action_checked id = true -> forall s,
  cursor_action id s = model_action id s.
Hypothesis test_sound : forall id, test_checked id = true -> forall s,
  cursor_test id s = model_test id s.
Hypothesis expr_sound : forall id, expr_checked id = true -> forall s,
  cursor_expr id s = model_expr id s.
Definition cursor_step := @machine_step S A nat nat nat cursor_action cursor_test cursor_expr.
Definition model_step := @machine_step S A nat nat nat model_action model_test model_expr.
Definition initial p i (c : configuration S A nat nat nat) := c = Running p (initial_state i) [].
Definition final (c : configuration S A nat nat nat) r := c = Halted r.
Definition structural_candidate p := ClangInventoryRefinement.tree_inventory nodes = true /\ translate_root nodes root = Some p.
Definition semantically_covered p := LeafCoverageRefinement.covered action_checked test_checked expr_checked p = true.
(* The independent full C++/Clang AST theorem is an explicit semantic
   input. This is separate from semantic proofs for the translated leaves.
   The silent instantiation is valid ONLY when the projected source trace
   has no externally observable events: use the labelled trace layer for
   observable I/O or acceptance events. *)
Definition source_cursor_correspondence p :=
  execution_refinement source_step (@silent_step _ Event cursor_step)
    source_init (initial p) source_final final.
Theorem source_candidate_refinement : forall p i events result,
  structural_candidate p -> semantically_covered p -> source_cursor_correspondence p ->
  executes source_step source_init source_final i events result ->
  events = [] /\ reaches model_step (Running p (initial_state i) []) (Halted result).
Proof.
  intros p i ev r Shape Cover Corr Run.
  destruct (refine_execution _ _ _ _ _ _ Corr i ev r Run) as [s [t [Init [Trace Final]]]].
  unfold initial in Init. unfold final in Final. subst s t.
  apply trace_native_reaches in Trace as [Silent Cursor]. split; [exact Silent|].
  eapply LeafCoverageRefinement.checked_leaves_terminal; [exact action_sound|exact test_sound|exact expr_sound|exact Cover|exact Cursor].
Qed.
Theorem source_candidate_no_undefined : forall p i,
  structural_candidate p -> semantically_covered p -> source_cursor_correspondence p ->
  ~ reaches model_step (Running p (initial_state i) []) (Halted Undefined) ->
  forall ev, ~ executes source_step source_init source_final i ev Undefined.
Proof.
  intros p i Shape Cover Corr Safe ev Run. apply Safe.
  exact (proj2 (source_candidate_refinement p i ev Undefined Shape Cover Corr Run)).
Qed.
End Bridge.
End ClangValidationRefinement.
