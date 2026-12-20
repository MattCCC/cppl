From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax CheckedSubstitution NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue
  NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeKernelProgram NativeKernelObjects
  NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelSizes NativeKernelBoxes NativeKernelInterface NativeKernelReturnCallOrder NativeKernelIndexParameterOrder NativeKernelIndexOrderExact NativeKernelIndexOrderClock NativeKernelDepth NativeKernelIndexOrderAgreement NativeKernelIndexClient NativeKernelSubstitution NativeKernelIndexShift NativeKernelIndexBinder.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.


Definition substitution_entry := rv -> rv -> rv -> exec rv.

Definition ts_correct (g : substitution_entry) := forall a b c t n k M m,
  below m M -> gives M a (enc_of_term t) -> gives M b (V_index n) -> gives M c (V_index k) ->
  term_fits t -> fits_index n -> fits_index k ->
  pure (g a b c) M m
    (computes (checked_shift index_bound n k t) enc_of_term term_fits) (overflows (checked_shift index_bound n k t)).

Definition ps_correct (g : substitution_entry) := forall a b c P n k M m,
  below m M -> gives M a (enc_of_prop P) -> gives M b (V_index n) -> gives M c (V_index k) ->
  prop_fits P -> fits_index n -> fits_index k ->
  pure (g a b c) M m
    (computes (checked_pshift index_bound n k P) enc_of_prop prop_fits) (overflows (checked_pshift index_bound n k P)).

Definition ti_correct (g : substitution_entry) := forall a b c t u k M m,
  below m M -> gives M a (enc_of_term t) -> gives M b (enc_of_term u) -> gives M c (V_index k) ->
  term_fits t -> term_fits u -> fits_index k ->
  pure (g a b c) M m
    (computes (checked_inst index_bound u k t) enc_of_term term_fits) (overflows (checked_inst index_bound u k t)).

Definition pi_correct (g : substitution_entry) := forall a b c P u k M m,
  below m M -> gives M a (enc_of_prop P) -> gives M b (enc_of_term u) -> gives M c (V_index k) ->
  prop_fits P -> term_fits u -> fits_index k ->
  pure (g a b c) M m
    (computes (checked_pinst index_bound u k P) enc_of_prop prop_fits) (overflows (checked_pinst index_bound u k P)).

Definition literal_correct (g : substitution_entry) :=
  forall a b M m t n,
    below m M -> gives M a (enc_of_term t) -> gives M b (V_index n) ->
    term_fits t -> fits_index n ->
    pure (g a b (RVal (VInt (KI 32) 0))) M m
      (computes (checked_shift index_bound n 0 t) enc_of_term term_fits)
      (overflows (checked_shift index_bound n 0 t)).

Record substitution_calls := Calls {
  ts : substitution_entry;
  ps : substitution_entry;
  ti : substitution_entry;
  pi : substitution_entry
}.

Definition correct_calls g :=
  ts_correct (ts g) /\ ps_correct (ps g) /\ ti_correct (ti g) /\ pi_correct (pi g) /\ literal_correct (ts g).

Definition base_calls refuse :=
  Calls
    (fun a b c => kernel refuse (substitution_function "shift" 0) [a;b;c])
    (fun a b c => kernel refuse (substitution_function "shift" 1) [a;b;c])
    (fun a b c => kernel refuse (substitution_function "instantiate" 0) [a;b;c])
    (fun a b c => kernel refuse (substitution_function "instantiate" 1) [a;b;c]).

Theorem base_correct : forall refuse, correct_calls (base_calls refuse).
Proof.
  intro refuse. unfold correct_calls. repeat split.
  - exact (shift_spec refuse).
  - exact (shift_proposition_spec refuse).
  - exact (instantiate_spec refuse).
  - exact (instantiate_proposition_spec refuse).
  - intros a b M m t n. exact (shift_from_zero refuse a b t n M m).
Qed.

Definition dispatch_substitution refuse add g i args :=
  match args with
  | [a;b;c] =>
      if Pos.eqb i (substitution_function "shift" 0) then ts g a b c else
      if Pos.eqb i (substitution_function "shift" 1) then ps g a b c else
      if Pos.eqb i (substitution_function "instantiate" 0) then ti g a b c else
      if Pos.eqb i (substitution_function "instantiate" 1) then pi g a b c else
      route_add add refuse i args
  | _ => route_add add refuse i args
  end.

Definition layer_entry order refuse g i a b c :=
  kernel_body refuse (dispatch_substitution refuse (ordered_add order refuse) g) i [a;b;c].

Definition advance_calls order refuse g :=
  Calls (layer_entry order refuse g (substitution_function "shift" 0))
        (layer_entry order refuse g (substitution_function "shift" 1))
        (layer_entry order refuse g (substitution_function "instantiate" 0))
        (layer_entry order refuse g (substitution_function "instantiate" 1)).

Lemma layer_literal : forall order refuse g a b,
  ts (advance_calls order refuse g) a b (RVal (VInt (KI 32) 0)) =
  ts (advance_calls order refuse g) a b (RVal (V_index 0)).
Proof. intros. apply shift_literal_cutoff. Qed.

Theorem lift_literal : forall order refuse g, ts_correct (ts (advance_calls order refuse g)) ->
  literal_correct (ts (advance_calls order refuse g)).
Proof.
  intros * Shift a b M m t n B A U T N. rewrite layer_literal.
  eapply Shift; try eassumption; [reflexivity|unfold fits_index; lia].
Qed.

Theorem dispatch_external : forall refuse add g i args,
  i <> substitution_function "shift" 0 -> i <> substitution_function "shift" 1 ->
  i <> substitution_function "instantiate" 0 -> i <> substitution_function "instantiate" 1 ->
  dispatch_substitution refuse add g i args = route_add add refuse i args.
Proof.
  intros * A B C D. destruct args as [|a [|b [|c [|x tail]]]]; try reflexivity.
  unfold dispatch_substitution. rewrite (proj2 (Pos.eqb_neq _ _) A),(proj2 (Pos.eqb_neq _ _) B),
    (proj2 (Pos.eqb_neq _ _) C),(proj2 (Pos.eqb_neq _ _) D). reflexivity.
Qed.
