From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax CheckedSubstitution NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue
  NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeKernelProgram NativeKernelObjects
  NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelSizes NativeKernelBoxes NativeKernelInterface
  NativeCxxPlatform NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandProducts
  NativeCxxOperandSelection NativeCxxSingleAction NativeCxxOperandPositions NativeCxxOperandSplits NativeCxxOperandPair
  NativeKernelRowOrder NativeKernelHelperSelection NativeKernelSubstitution NativeKernelWalkOrder
  NativeKernelTermShiftOrder NativeKernelPropShiftOrder NativeKernelTermInstOrder NativeKernelPropInstOrder.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
#[local] Unset Lia Cache.

(* The evaluator can choose a height from the input objects alone. Only
   count the structure used by term and proposition encodings. In particular
   this traversal does not follow references or pointers in the heap. *)
Fixpoint object_nodes (v : value) : nat :=
  match v with
  | VObj _ fs => S (fold_right (fun p n => object_nodes (snd p) + n) 0 fs)
  | VVec _ xs => S (fold_right (fun x n => object_nodes x + n) 0 xs)
  | VAlt _ x | VUniq (Some x) => S (object_nodes x)
  | _ => 1
  end.

Lemma children_nodes : forall ts,
  Forall (fun t => term_size t <= object_nodes (enc_of_term t)) ts ->
  NativeKernelSizes.total term_size ts <= NativeKernelSizes.total object_nodes (map enc_of_term ts).
Proof.
  intros ts H. unfold NativeKernelSizes.total. induction H; cbn [map fold_right]; lia.
Qed.

Lemma term_nodes : forall t, term_size t <= object_nodes (enc_of_term t).
Proof.
  apply term_ind'; intros;
    rewrite ?enc_term_var, ?enc_term_lit, ?enc_term_call, ?enc_term_prim, ?enc_term_proj,
            ?enc_term_elem, ?enc_term_flit, ?enc_term_fprim;
    try match goal with H : Forall _ _ |- _ => apply children_nodes in H; unfold NativeKernelSizes.total in H end;
    cbn [object_nodes snd fold_right term_size]; lia.
Qed.

Lemma proposition_nodes : forall P, walk_size P <= object_nodes (enc_of_prop P).
Proof.
  induction P as [T x y|T P IHP|T P IHP|P IHP Q IHQ|P IHP Q IHQ|P IHP Q IHQ|].
  1: pose proof (term_nodes x); pose proof (term_nodes y).
  all: rewrite ?enc_prop_eq, ?enc_prop_all, ?enc_prop_ex, ?enc_prop_imp, ?enc_prop_and,
               ?enc_prop_or, ?enc_prop_false;
       cbn [object_nodes box snd fold_right walk_size]; lia.
Qed.

Definition argument_nodes M r :=
  match r with
  | RVal v => object_nodes v
  | RLoc p => match fetch M p with Some v => object_nodes v | None => 0 end
  | RMove _ => 0
  end.

Lemma given_nodes : forall M r v, gives M r v -> argument_nodes M r = object_nodes v.
Proof.
  intros M [w|p|p] v G; cbn [gives argument_nodes] in *; [now subst|now rewrite G|contradiction].
Qed.

Definition walk_with_inputs E pick i a b c : exec rv :=
  fun d s => walks E pick (S (argument_nodes (memory s) a + argument_nodes (memory s) b)) i [a;b;c] d s.

Lemma inputs_suffice : forall E pick i a b c M n P X,
  pure (walks E pick (S (argument_nodes M a + argument_nodes M b)) i [a;b;c]) M n P X ->
  pure (walk_with_inputs E pick i a b c) M n P X.
Proof. intros E pick i a b c M n P X [o [Run Ok]]. exists o. split; assumption. Qed.
