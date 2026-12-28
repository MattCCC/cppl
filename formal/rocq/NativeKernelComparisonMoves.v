From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Normalize NativeTypeAdmission NativeExecution NativeCxxSyntax NativeCxxParser
  NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeCxxMaps
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelTypes
  NativeKernelInterface NativeKernelTerms NativeKernelPolynomials NativeKernelSizes NativeKernelDescriptions NativeKernelArithmetic
  NativeKernelCells NativeKernelFactSteps NativeKernelReader NativeKernelWork NativeKernelReading NativeKernelRendering
  NativeKernelTreeCopies NativeKernelPrimitiveResults NativeKernelContext NativeKernelPredicates NativeKernelFloatValues NativeKernelPrimitiveStart
  NativeKernelPrimitiveMoves NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxReadOrder
  NativeCxxOperandSelection NativeCxxOrderedReads NativeKernelRowOrder NativeKernelHelperSelection NativeKernelIndexedSites.
Import ListNotations.
#[local] Unset Lia Cache.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.

Definition indexed_moves (pick : selection) E fixed (us : list operand) k :=
  match fixed, us with
  | false, [Operand Name _ []; Operand Name _ [_]; Operand Action _ [_]] =>
      selected pick us k
  | _, _ => among E fixed us k
  end.

Example comparison_groups :
  map (map (fun e => (role_of e, List.length (moved_names e))))
    (indexed_arguments (here "normalize_primitive")) =
  List.repeat [(Name,0);(Name,1);(Action,1)] 4.
Proof. vm_compute. reflexivity. Qed.

Definition primitive_body : helper (here "normalize_primitive") 5 :=
  ltac:(let src := constr:(fun E args => match args with
          | [a; b; c; d; e] =>
              kernel_body E (kernel E) (here "normalize_primitive") [a; b; c; d; e]
          | _ => undefined end) in abstract_helper src).

Definition comparison_call pick E := grouped_body primitive_body (indexed_moves pick) E.

Lemma captured_primitive : forall E a b c d e,
  grouped_body primitive_body (@among rv) E [a;b;c;d;e] =
    kernel_body E (kernel E) (here "normalize_primitive") [a;b;c;d;e].
Proof. intros. apply as_captured. reflexivity. Qed.

(* Use precisely the original primitive_case contract, including the
   generation of the moved vector and the caller's step counter. *)
Definition primitive_contract o w s ts :
    (platform -> positive -> list rv -> exec rv) -> Prop :=
  ltac:(let original := eval lazy beta delta [primitive_case] in (primitive_case o w s ts) in
        let lifted := eval pattern kernel in original in
        lazymatch lifted with ?body _ => exact body end).

Lemma original_contract : forall o w s ts,
  primitive_contract o w s ts kernel = primitive_case o w s ts.
Proof. reflexivity. Qed.

Definition indexed_dispatch pick E i :=
  if Pos.eqb i (here "normalize_primitive") then comparison_call pick E else kernel E i.

Ltac comparison_entry :=
  lazymatch goal with
  | |- wp (indexed_dispatch ?pick ?E _ ?args) ?Q ?X ?s =>
      let comp := eval lazy beta iota zeta delta [comparison_call primitive_body grouped_body indexed_moves]
        in (comparison_call pick E args) in
      lazymatch comp with
      | context [selected pick _ _] => change (wp comp Q X s)
      | context [in_any_order (turn E _) _ _] => change (wp comp Q X s)
      end
  end.

Ltac indexed_read_step :=
  lazymatch goal with
  | |- wp (selected _ _ _) _ _ _ =>
      apply select_reads;
      [repeat lazymatch goal with |- Forall _ _ => constructor end;
       unfold reads_operand; cbn [act]
      |cbv beta iota zeta delta [in_turn spread act]]
  | |- ?x = ?x => reflexivity
  end.

#[local] Ltac enter ::= comparison_entry.
#[local] Ltac primitive_run ::=
  repeat (repeat (first [indexed_read_step | primitive_step]);
          try (split_if; try (exfalso; cbn [List.length arity Z.to_nat] in *; first [congruence|lia]))).

Theorem selected_comparisons : forall pick o w s x y, int_ty_ok w s = true ->
  In o [OLt; OGt; OLe; OGe] -> primitive_contract o w s [x; y] (indexed_dispatch pick).
Proof.
  intros pick o w s x y Ok H. destruct H as [<-|[<-|[<-|[<-|[]]]]].
  - primitive_comparison w s x y.
  - primitive_comparison w s y x.
  - primitive_comparison w s y x.
  - primitive_comparison w s x y.
Qed.

Example missing_counter : forall pick E a b c d,
  comparison_call pick E [a;b;c;d] = undefined.
Proof. intros. apply wrong_arity. discriminate. Qed.
