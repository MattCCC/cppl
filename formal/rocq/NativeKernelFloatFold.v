(* kernel/src/float_terms.cpp: fold, the value of a primitive on literals. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require FloatRound FloatEncode FloatOps FloatKernel.
From CppL Require Import Syntax Semantics Typing Normalize NativeTypeAdmission NativeExecution NativeCxxSyntax
  NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic
  NativeKernelTypes NativeKernelInterface NativeKernelBoxes NativeKernelTerms NativeKernelFactSteps NativeTermOrder NativeKernelFloatValues NativeKernelFloatTermSteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.

Abbreviation here name nth := ltac:(function_number "kernel/src/float_terms.cpp" name nth) (only parsing).

(* The operands fold takes: as many as the operation has, canonical in the
   format they are read in, under an annotation of the operation's kind. *)
Definition foldable (o : fop) (T : ty) (F : fmt) (xs : list Z) : Prop :=
  Forall (canonical F) xs /\
  match o, T, xs with
  | (FAdd | FSub | FMul | FDiv | FEq | FLt | FLe | FUnord), TFloat G, [_; _] => G = F
  | (FNeg | IsNan | IsInf | IsFinite | Signbit), TFloat G, [_] => G = F
  | FConvert, TFloat _, [_] => True
  | FTrunc, TInt w _, [_] => int_ok w = true
  | _, _, _ => False
  end.
Ltac folded_value :=
  uncomputed; undecided; leave; unfold term_result; lazymatch goal with |- exists u, _ /\ decided u ?e => exists e end; split; reflexivity.
Lemma fold_spec : forall refuse a b c d o T F vs xs M n,
  below n M -> gives M a (VEnum E_FloatOp (Z.of_nat (fop_number o))) -> gives M (RLoc b) (enc_ty T) -> ty_fits T ->
  gives M (RLoc c) (VVec (RInt (KU 64)) vs) -> words vs = Some xs -> gives M d (V_fmt F) -> foldable o T F xs ->
  pure (kernel refuse (here "fold" 0) [a; RLoc b; RLoc c; d]) M n
    (term_result (nfprim o T (map (FLit F) xs))) only_allocation.
Proof.
  intros refuse a b c d o T F vs xs M n B A1 A2 Ty A3 Ws A4 [Cs Sh]. references.
  apply words_map in Ws. subst vs.
  destruct o; destruct T as [w s|i us|U k|G]; destruct xs as [|x [|y [|z xs]]]; simpl in Sh; try contradiction.
  all: repeat match goal with H : Forall _ (_ :: _) |- _ => inversion_clear H end.
  all: try subst G; operand_ranges.
  all: unfold nfprim; cbn [map flit_bits fold1 fold2 order2].
  all: enter; inline_terms; inline (here "beyond_bound" 0); inline (here "fail" 0); unfold pure; term_run.
  all: folded_value.
Qed.
#[export] Hint Extern 3 (foldable _ _ _ _) =>
  unfold foldable; split; [repeat constructor; assumption | first [reflexivity | assumption | exact Logic.I]] : kernel_specs.
#[export] Hint Resolve fold_spec : kernel_specs.
(* The bits fold is given, and an integer literal's value read in its own type. *)
#[export] Hint Extern 1 (words _ = Some _) => reflexivity : kernel_specs.
#[export] Hint Extern 1 (fits_wide (twrap _ _ _)) => rewrite representable_twrap by assumption; assumption : kernel_specs.
