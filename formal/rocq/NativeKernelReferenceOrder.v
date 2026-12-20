From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandSelection
  NativeCxxBindingOrders NativeCxxParameterCell NativeCxxParameterOrder NativeCxxSemantics NativeCxxReadOrder
  NativeKernelProgram NativeKernelInterface NativeKernelLogic NativeKernelGuardParameters.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Section References.
Variable E : platform.
Variable layout : sym -> option (list (sym * rty * option value)).

Definition reference_entries (ps : list parameter) :=
  map (fun p => bind_slot E layout (fst p) (snd p)) ps.

(* Every reference check at the initial store either produces its
   original place or stops with Undefined. Aliasing is immaterial. *)
Lemma reference_check : forall t p d s,
  inspection d s (bind_slot E layout t p).
Proof.
  intros t p d s.
  change ((exists r, bind_reference E layout t (RLoc p)
     (fun q => NativeCxxMachine.ret (RLoc q)) d s = Some (Returned s r)) \/
    bind_reference E layout t (RLoc p)
      (fun q => NativeCxxMachine.ret (RLoc q)) d s = Some Undefined).
  destruct t; try solve [left; exists (RLoc p); reflexivity];
    cbv beta iota delta [bind_reference chain peek];
    destruct (fetch (memory s) p) as [v|]; try solve [right; reflexivity].
  all: repeat match goal with |- context [if ?c then _ else _] => destruct c end;
    first [right; reflexivity | left; exists (RLoc p); reflexivity].
Qed.

Lemma reference_inspections : forall ps d s,
  Forall (inspection d s) (reference_entries ps).
Proof.
  induction ps as [|[t p] ps IH]; intros d s; [constructor|].
  constructor; [apply reference_check|apply IH].
Qed.

Lemma reference_sequence : forall ps k d s,
  in_turn false (reference_entries ps) k d s = bind_places E layout ps k d s.
Proof.
  induction ps as [|[t p] ps IH]; intros k d s; [reflexivity|].
  cbn [bind_places reference_entries map in_turn bind_slot act fst snd].
  unfold chain at 1.
  destruct t; try apply IH; cbv beta iota delta [bind_reference chain peek];
    destruct (fetch (memory s) p) as [v|]; try reflexivity;
    repeat match goal with |- context [if ?c then _ else _] => destruct c end;
    first [reflexivity | apply IH].
Qed.

Theorem reference_permutation : forall ps order run,
  arranged rv (reference_entries ps) order run ->
  forall k d s, run k d s = bind_places E layout ps k d s.
Proof.
  intros * Plan k d s.
  rewrite (inspect_order _ _ _ _ Plan _ _ (reference_inspections _ d s)).
  apply reference_sequence.
Qed.

Definition ordered_references pick ps k := selected pick (reference_entries ps) k.

Theorem reference_selection : forall pick ps k d s,
  ordered_references pick ps k d s = bind_places E layout ps k d s.
Proof.
  intros. unfold ordered_references.
  destruct (selected_run pick (reference_entries ps) k s) as (order & run & Plan & Run).
  rewrite Run. exact (reference_permutation _ _ _ Plan k d s).
Qed.

Theorem selected_references_defined : forall pick ps k d s,
  ordered_references pick ps k d s <> Some Undefined ->
  Forall (ready_arg (memory s)) ps /\
    ordered_references pick ps k d s = k (map place_arg ps) d s.
Proof. intros. rewrite reference_selection in *. now apply reference_pack. Qed.

End References.
