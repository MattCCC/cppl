From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax CheckedSubstitution NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue
  NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeKernelProgram NativeKernelObjects
  NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelSizes NativeKernelBoxes NativeKernelInterface NativeKernelReturnCallOrder NativeKernelIndexParameterOrder NativeKernelIndexOrderExact NativeKernelIndexOrderClock NativeKernelDepth NativeKernelIndexOrderAgreement NativeKernelIndexClient NativeKernelSubstitution NativeKernelIndexShift NativeKernelSubstitutionCalls NativeKernelSubstitutionLayer.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.


#[local] Hint Resolve index_client index_next_binder : kernel_specs.

Theorem raise_term_instantiate : forall order refuse g,
  ti_correct (ti g) -> ts_correct (ts g) ->
  ti_correct (ti (advance_calls order refuse g)).
Proof.
  intros order refuse g First Second a b b' t u k M m B A1 A2 A3 T U K0.
  unfold ti_correct in First. unfold ts_correct in Second.
  change (ti (advance_calls order refuse g)) with
    (layer_entry order refuse g (substitution_function "instantiate" 0)).
  next_enter order refuse g (substitution_function "instantiate" 0) a b b'.
  known_bounds. repeat bind. destruct t as [i | w s v | d ts | o w s ts | D i u' | D u' x | Fl b0 | o U' ts].
  all: known_bounds; next_run.
  all: try solve [overflowed].
  all: try solve [leave_tree].
  (* A variable: the bound one, one of an outer binder, one of an inner one. *)
  all: try (rewrite checked_inst_var; destruct (Nat.eqb_spec i k); try (exfalso; lia)).
  all: try solve [subst; leave; first [eassumption | eexists; split; [eassumption | split; [reflexivity | assumption]]]].
  all: try (destruct (Nat.ltb_spec k i); try (exfalso; lia)).
  all: try solve [leave; eexists; split; [reflexivity | split; [rewrite enc_term_var; repeat f_equal; lia | fits_tac]]].
  all: traverse_arguments (checked_inst index_bound u k).
  all: next_arguments.
Qed.

#[local] Hint Extern 1 (pure (ordered_add ?order ?refuse (RVal (V_index ?c)) (RVal (VInt (KU 32) 1))) _ _ _ _) =>
  eapply (index_client order refuse _ _ c 1 (KU 32) (KU 32));
  [below_tac | reflexivity | reflexivity | assumption | unfold fits_index; lia | reflexivity | left; reflexivity]
  : kernel_specs.

Theorem raise_proposition_shift : forall order refuse g,
  ts_correct (ts g) -> ps_correct (ps g) ->
  ps_correct (ps (advance_calls order refuse g)).
Proof.
  intros order refuse g First Second a b b' P n c M m B A1 A2 A3 HP N C.
  unfold ts_correct in First. unfold ps_correct in Second.
  change (ps (advance_calls order refuse g)) with
    (layer_entry order refuse g (substitution_function "shift" 1)).
  next_enter order refuse g (substitution_function "shift" 1) a b b'.
  known_bounds. repeat bind.
  destruct (Nat.eq_dec n 0) as [-> | N0].
  { next_run. all: first [exfalso; lia | solve [overflowed] | leave; eexists; split; [reflexivity | split; [reflexivity | assumption]]]. }
  destruct P as [U x y | U P | U P | P Q | P Q | P Q |].
  all: known_bounds; next_run.
  all: try (exfalso; lia).
  all: rewrite ?checked_pshift_walk in * by assumption.
  all: try solve [overflowed].
  all: solve [leave_tree].
Qed.

Theorem raise_proposition_instantiate : forall order refuse g,
  ti_correct (ti g) -> pi_correct (pi g) ->
  pi_correct (pi (advance_calls order refuse g)).
Proof.
  intros order refuse g First Second a b b' P u k M m B A1 A2 A3 HP U K0.
  unfold ti_correct in First. unfold pi_correct in Second.
  change (pi (advance_calls order refuse g)) with
    (layer_entry order refuse g (substitution_function "instantiate" 1)).
  next_enter order refuse g (substitution_function "instantiate" 1) a b b'.
  known_bounds. repeat bind. unfold checked_pinst in *.
  destruct P as [T x y | T P | T P | P Q | P Q | P Q |].
  all: known_bounds; next_run.
  all: unfold checked_pinst in *.
  all: try solve [overflowed].
  all: solve [leave_tree].
Qed.
