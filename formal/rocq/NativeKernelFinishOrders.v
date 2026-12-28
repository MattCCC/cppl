(* Keep the receiver check and change only the call to round_cell
   inside the captured floating-point finalization routine. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import FloatRound.
From CppL Require FloatOps FloatEncode FloatCell FloatKernel Semantics.
From CppL Require Import Syntax NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger
  NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeKernelProgram NativeKernelObjects
  NativeKernelEncoding NativeKernelValues NativeKernelLogic NativeKernelTypes.
From CppL Require Import NativeCxxPlatform NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandProducts
  NativeCxxOperandSelection NativeCxxSingleAction NativeCxxOperandPositions NativeCxxOperandSplits NativeCxxOperandPair
  NativeKernelRowOrder NativeKernelHelperSelection NativeKernelWalkOrder.
From CppL Require Import NativeKernelFloatingCells NativeKernelNumericResults NativeKernelRoundOrder.
Import FloatingHints.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope Z_scope.
Unset Lia Cache.


Abbreviation finish_id := (here "floating::Evaluator::finish") (only parsing).

Definition finish_code (E : platform) :
    (list rv -> exec rv) -> rv -> rv -> rv -> exec rv :=
  ltac:(let src := constr:(fun p a q => kernel_body E (kernel E) finish_id [p;a;q]) in
        let body := eval residual in src in
        let target := constr:(call_member (kernel E) C_Evaluator round_id) in
        let lifted := eval pattern target in body in
        lazymatch lifted with ?f _ =>
          exact (fun round => f (call_member (fun _ => round) C_Evaluator round_id))
        end).

Lemma original_finish : forall E p a q,
  finish_code E (kernel E round_id) p a q =
    kernel_body E (kernel E) finish_id [p;a;q].
Proof. reflexivity. Qed.

Definition finish_with pick E := finish_code E (helper_call round_cell_body pick E).

Ltac enter_finish :=
  lazymatch goal with
  | |- pure (finish_with ?pick ?E ?p ?a ?q) ?M ?n ?P ?X =>
      let body := eval lazy beta iota zeta delta [finish_with finish_code] in
          (finish_with pick E p a q) in
      lazymatch body with
      | context [helper_call round_cell_body pick E] => change (pure body M n P X)
      end
  end.

Ltac selected_round_call :=
  lazymatch goal with
  | |- wp (helper_call round_cell_body _ _ _) _ _ _ =>
      tidy; known_results; powers; small_mods; rewrite ?Z.add_simpl_r;
      eapply wp_pure;
      [eapply selected_round_cell; solve [eauto with kernel_specs]
      |result_tac; shapes
      |cbv beta; intros; match goal with H : nothing _ |- _ => destruct H end]
  end.

Ltac finish_drive :=
  repeat (repeat (first [selected_round_call | braced | aggregate | plain_test | other_match | places | sign_test | spaceship | step | own_part];
                  try converts;
                  try rounded_known; try numbers);
          try tidy; try known_results; try numbers; try powers; try settle_tests;
          try (split_if; try tidy; try (exfalso; first [congruence | lia])));
  try side.

Theorem scheduled_finish : forall pick refuse p a q F rs c M k,
  below k M -> gives M (RLoc p) (V_evaluator F) -> gives M a (VBool rs) -> gives M q (V_cell c) -> fine (model F) c ->
  pure (finish_with pick refuse (RLoc p) a q) M k
    (yields (VInt (KU 64) (FloatKernel.finish (model F) rs c))) nothing.
Proof.
  intros pick refuse p a q F rs c M k B T A Q Hc. pose proof Hc as (N & E & Fn).
  destruct c as [[n e] s]. cbn [fst snd] in *. this_place.
  destruct q as [w|l|l]; cbn [gives] in Q; [subst w | | contradiction].
  all: destruct (FloatCell.round_cell (model F) n e s) as [[m g]|] eqn:R.
  all: try (destruct (round_shape (model F) n e s m g N ltac:(lia) Fn R) as [Hg Hm];
            pose proof (body_bound (model F) m g Hg Hm) as Bd).
  all: destruct F, rs; numbers; enter_finish; repeat bind; finish_drive.
  all: leaf; unfold FloatKernel.finish; cbn [fst snd]; rewrite R; model_side.
Qed.

Theorem finish_orders_agree : forall pick E E' p a q F rs c M k,
  below k M -> gives M (RLoc p) (V_evaluator F) -> gives M a (VBool rs) ->
  gives M q (V_cell c) -> fine (model F) c ->
  let r := RVal (VInt (KU 64) (FloatKernel.finish (model F) rs c)) in
  exists t u, ends (kernel E finish_id [RLoc p;a;q]) (State M k) (Returned t r) /\
    ends (finish_with pick E' (RLoc p) a q) (State M k) (Returned u r) /\
    memory t = M /\ memory u = M.
Proof.
  intros pick E E' p a q F rs c M k B T A C H r.
  destruct (finish_spec E p a q F rs c M k B T A C H)
    as [[t v|t err| |] [L Q]]; try contradiction; destruct Q as [X [_ R]]; [unfold yields in R; subst v|contradiction].
  destruct (scheduled_finish pick E' p a q F rs c M k B T A C H)
    as [[u v|u err| |] [D Q]]; try contradiction; destruct Q as [Y [_ V]]; [unfold yields in V; subst v|contradiction].
  exists t, u. unfold r. auto.
Qed.
