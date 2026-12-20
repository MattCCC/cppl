From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax CheckedSubstitution NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue
  NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeKernelProgram NativeKernelObjects
  NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelSizes NativeKernelBoxes NativeKernelInterface NativeKernelReturnCallOrder NativeKernelImmediateCall NativeKernelGuardParameters.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.

Local Abbreviation index_id := ltac:(function_number "kernel/src/substitution.cpp" "checked_index_add" 0) (only parsing).
Definition index_type := RInt (KU 32).
Definition index_param x := Param (TyName "std::uint32_t" []) x.

Definition index_reversed refuse call a b :=
  match kernel_function index_id with
  | Some f =>
      match fn_params f, fn_body f with
      | [p;q], Some stmt =>
          reversed_entry kernel_names kernel_global kernel_layout refuse kernel_tables call f
            p q index_type index_type a b index_type stmt
      | _,_ => undefined
      end
  | None => undefined
  end.

Theorem index_signature : exists f stmt,
  kernel_function index_id = Some f /\
  direct_pair kernel_names f (index_param "index") (index_param "amount")
    index_type index_type index_type stmt.
Proof.
  let f := eval vm_compute in (kernel_function index_id) in
  match f with Some ?body => exists body end.
  eexists. unfold direct_pair. repeat split; try reflexivity; discriminate.
Qed.

Theorem index_forward_body : forall refuse call a b,
  exists f stmt, kernel_function index_id = Some f /\ fn_body f = Some stmt /\
  kernel_body refuse call index_id [a;b] =
    guard_exit (fn_noexcept f) (bind_params kernel_names kernel_layout refuse (scope_of f)
      [index_param "index";index_param "amount"] [a;b] []
      (continue_body kernel_names kernel_global kernel_layout refuse kernel_tables call
        (scope_of f) (ByValue index_type) stmt)).
Proof.
  intros *.
  destruct index_signature as [f [stmt [Find [Params [Len [Body [Kind [Free _]]]]]]]].
  exists f,stmt. split; [exact Find|]. split; [exact Body|]. unfold kernel_body. rewrite Find.
  rewrite (saturated_free _ _ _ _ _ _ _ _ _ Body Kind Free [a;b] Len), Params. reflexivity.
Qed.

Theorem index_reversed_spec : forall refuse call a b i n k l M m,
  below m M -> gives M a (VInt k (Z.of_nat i)) -> gives M b (VInt l (Z.of_nat n)) -> fits_index i -> fits_index n ->
  k = KU 32 -> l = KU 32 \/ l = KI 32 ->
  pure (index_reversed refuse call a b) M m
    (computes (checked_index_add index_bound i n) (fun j => V_index j) fits_index) (overflows (checked_index_add index_bound i n)).
Proof.
  intros refuse call a b i n k l M m B A1 A2 I N -> L. pose proof index_bound_value as IB. numerals. unfold checked_index_add.
  let f := constr:(fun x y => index_reversed refuse call x y) in
  let r := eval residual in f in let e := eval cbv beta in (r a b) in
    change (index_reversed refuse call a b) with e.
  destruct L as [-> | ->]; repeat bind; run.
  all: try (leave; right; split; [reflexivity|]; destruct (Nat.ltb_spec (i + n) index_bound); [lia | reflexivity]).
  all: leave; destruct (Nat.ltb_spec (i + n) index_bound); try lia; eexists; split; [reflexivity|]; split; [do 2 f_equal; lia | numerals; lia].
Qed.
