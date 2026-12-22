(* Normalization of the two operations that exchange operands. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require FloatRound FloatEncode FloatOps FloatKernel.
From CppL Require Import Syntax Semantics Typing Normalize NativeTypeAdmission NativeExecution NativeCxxSyntax
  NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic
  NativeKernelTypes NativeKernelInterface NativeKernelBoxes NativeKernelTerms NativeKernelFactSteps NativeTermOrder NativeKernelFloatValues NativeKernelFloatTermSteps NativeKernelFloatFold NativeKernelFloatNormal
  NativeKernelFloatNormalCommutative NativeCxxPlatform NativeCxxOperands NativeCxxOperandSelection NativeKernelRowOrder
  NativeCxxOperandSplits NativeCxxOperandProducts NativeKernelHelperSelection NativeKernelIndexedSites NativeKernelComparisonMoves.
Import ListNotations.
Unset Lia Cache.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.

Abbreviation here name nth := ltac:(function_number "kernel/src/float_terms.cpp" name nth) (only parsing).
(* Both the arity check and compare(operands[0], operands[1]) have
   two actions. The arity helper uses parameter cells. Indexing the
   vector before the conditional swap leaves the counter untouched. *)
Definition two_indices (pick : selection) E fixed (us : list operand) k :=
  match fixed, us with
  | false, [Operand Action _ []; Operand Action _ []] => selected pick us k
  | _, _ => among E fixed us k
  end.

Example comparison_site :
  map (map (fun e => (role_of e, List.length (moved_names e))))
    (indexed_arguments (here "normalize_float_primitive" 0)) = [[(Action,0);(Action,0)]].
Proof. vm_compute. reflexivity. Qed.

Definition float_normal_body : helper (here "normalize_float_primitive" 0) 3 :=
  ltac:(capture_helper).

Lemma captured_float_normal : forall E a b c,
  grouped_body float_normal_body (@among rv) E [a;b;c] =
    kernel_body E (kernel E) (here "normalize_float_primitive" 0) [a;b;c].
Proof. intros. apply as_captured. reflexivity. Qed.

Definition exchange_call pick E := grouped_body float_normal_body (two_indices pick) E.
Definition exchange_dispatch pick E i :=
  if Pos.eqb i (here "normalize_float_primitive" 0) then exchange_call pick E else kernel E i.

Definition float_normal_contract o T ts :
    (platform -> positive -> list rv -> exec rv) -> Prop :=
  ltac:(let original := eval lazy beta delta [normalizes] in (normalizes o T ts) in
        let lifted := eval pattern kernel in original in
        lazymatch lifted with ?body _ => exact body end).

Lemma original_float_normal : forall o T ts,
  float_normal_contract o T ts kernel = normalizes o T ts.
Proof. reflexivity. Qed.

Ltac exchange_entry :=
  lazymatch goal with
  | |- wp (exchange_dispatch ?pick ?E _ ?args) ?Q ?X ?s =>
      let comp := eval lazy beta iota zeta delta [exchange_call float_normal_body grouped_body two_indices]
        in (exchange_call pick E args) in
      lazymatch comp with context [selected pick _ _] => change (wp comp Q X s) end
  end.

#[local] Ltac start_parameters ::=
  exchange_entry; inline (here "fail" 0);
  repeat first [take_annotation | term_step].

(* Two operands that each give some text, from any later counter. *)
Definition texts (r : rv) := exists x, r = RVal (VStr x).

Lemma text_pair : forall M n pick u v k Q E,
  NativeCxxPermutations.argument_contract M n only_allocation u texts ->
  NativeCxxPermutations.argument_contract M n only_allocation v texts ->
  all_spent [u; v] = [] ->
  (forall j x y, n <= j -> wp (k [RVal (VStr x); RVal (VStr y)]) Q E (State M j)) ->
  (forall j e, n <= j -> only_allocation e -> E (State M j) e) ->
  wp (selected pick [u; v] k) Q E (State M n).
Proof.
  intros M n pick u v k Q E U V Spent Done Fail. apply wp_selected.
  refine (proj2 (NativeCxxArgumentOrder.argument_orders _ plain_platform [u; v] k M n only_allocation
    [texts; texts] Q E _ Spent _ Fail)).
  - repeat constructor; assumption.
  - intros j rs Le R.
    inversion R as [|P r Ps rs' X R']; subst.
    inversion R' as [|P' r' Ps' rs'' Y R'']; subst.
    inversion R''; subst. destruct X as [x ->], Y as [y ->]. now apply Done.
Qed.

#[local] Opaque selected.
Ltac literal_group :=
  lazymatch goal with
  | |- wp (selected _ ?us _) _ _ _ =>
      lazymatch us with context [acquire] =>
        first [apply selected_single;
                 [solve [at_most_one] | cbv beta iota zeta delta [in_turn spread act]]
              | eapply text_pair;
                [later_row; cbn [act]; unfold pure | later_row; cbn [act]; unfold pure | reflexivity
                |let j := fresh "j" in let x := fresh "x" in let y := fresh "y" in let Le := fresh "Le" in
                 intros j x y Le; cbv beta iota
                |let m := fresh "m" in let ex := fresh "ex" in let Le := fresh "Le" in
                 let H := fresh "Hfail" in intros m ex Le H; cbv beta iota]]
      end
  | |- returns _ _ texts _ _ => solve [leave; eexists; reflexivity]
  end.
Ltac exchange_group :=
  lazymatch goal with
  | |- wp (selected _ [Operand _ (chain _ _) _; Operand _ _ _] _) _ _ _ =>
      lazymatch goal with
      | |- wp (selected _ [Operand _ ?m _; _] _) _ _ _ =>
          lazymatch m with context [MSize] => selected_row_step | _ => indexed_read_step end
      end
  | |- wp (selected _ [Operand _ (watched (Operand _ (chain _ _) _)) _; Operand _ _ _] _) _ _ _ =>
      lazymatch goal with
      | |- wp (selected _ [Operand _ ?m _; _] _) _ _ _ =>
          lazymatch m with context [MSize] => selected_row_step | _ => indexed_read_step end
      end
  | |- wp (selected _ _ _) _ _ _ =>
      first [apply selected_single;
               [solve [at_most_one] | cbv beta iota zeta delta [in_turn spread act]]
            | indexed_read_step]
  | |- _ = _ => reflexivity
  | _ => selected_row_step
  end.
Ltac exchange_step := first [literal_group | exchange_group].

#[local] Ltac term_run ::=
  repeat (repeat (first [exchange_step | term_step | progress cbn [spent]]); try (split_if; try excluded)).

Theorem selected_add_order : forall pick T t0 t1,
  float_normal_contract FAdd T [t0; t1] (exchange_dispatch pick).
Proof. intros pick T t0 t1. normalize_exchange T. Qed.

Theorem selected_mul_order : forall pick T t0 t1,
  float_normal_contract FMul T [t0; t1] (exchange_dispatch pick).
Proof. intros pick T t0 t1. normalize_exchange T. Qed.

Example exchange_without_operands : forall pick E a b, exchange_call pick E [a;b] = undefined.
Proof. intros. apply wrong_arity. discriminate. Qed.
